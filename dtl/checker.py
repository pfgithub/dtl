"""Run the pinned kernel and map its results onto a DTL document."""

from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
from queue import Empty, Queue
import re
import subprocess
import tempfile
from threading import Thread

from .compiler import Compiler


ROOT = Path(__file__).resolve().parent.parent
BACKEND = ROOT / "backend" / "DTL.lean"
KERNEL = os.environ.get("DTL_LEAN", "lean")
VERSION = "4.19.0"


class BackendError(Exception):
    pass


@dataclass
class Diagnostic:
    start: int
    end: int
    message: str


@dataclass
class Analysis:
    compilation: object
    diagnostics: list = field(default_factory=list)
    checked: dict = field(default_factory=dict)
    raw: str = ""
    sites: list = field(default_factory=list)


def decode_hex(match):
    try:
        return bytes.fromhex(match.group(1)).decode()
    except (ValueError, UnicodeError):
        return match[0]


def source_names(message):
    substitutions = (
        r"(?:(?:_root_\.)?DTLUser\.)?\bd_([0-9a-f]+)",
        r"(?:DTLUser\.)?m_([0-9a-f]+)",
        r"(?:last|v)_\d+_([0-9a-f]+)",
        r"\bu_([0-9a-f]+)",
    )
    for pattern in substitutions:
        message = re.sub(pattern, decode_hex, message)
    return message


class Checker:
    def __init__(self, lean=KERNEL):
        self.lean = lean
        self.cache = None

    def run(self, args, *, cwd=None, env=None, timeout=60):
        try:
            return subprocess.run([self.lean, *args], cwd=cwd, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=timeout, check=False)
        except FileNotFoundError as exc:
            raise BackendError(f"Lean {VERSION} was not found. Install the pinned toolchain or set DTL_LEAN.") from exc
        except subprocess.TimeoutExpired as exc:
            raise BackendError("Lean checking timed out") from exc

    def prepare(self):
        if self.cache is not None:
            return self.cache
        probe = self.run(["--version"], cwd=ROOT)
        if probe.returncode or not re.search(rf"version {re.escape(VERSION)}(?:[, ])", probe.stdout):
            raise BackendError(f"expected Lean {VERSION}\n{probe.stdout.strip()}")
        digest = hashlib.sha256(BACKEND.read_bytes() + probe.stdout.encode()).hexdigest()[:16]
        directory = Path(os.environ.get("DTL_CACHE", ROOT / ".dtl-build")).resolve() / digest
        directory.mkdir(parents=True, exist_ok=True)
        artifact = directory / "DTL.olean"
        if not artifact.exists():
            with tempfile.TemporaryDirectory(dir=directory) as temporary:
                fresh = Path(temporary) / "DTL.olean"
                built = self.run(["-o", str(fresh), str(BACKEND)], cwd=ROOT)
                if built.returncode:
                    raise BackendError("could not build the DTL kernel interface\n" + built.stdout)
                fresh.replace(artifact)
        self.cache = directory
        return directory

    def check(self, source, *, editor=False, document=None):
        result = Compiler(source, editor=editor).compile()
        report = Analysis(result)
        report.diagnostics.extend(Diagnostic(e.start, e.end, str(e)) for e in result.errors)
        report.raw, status = self.check_backend(result, document)
        self.read_output(report, report.raw, status)
        return report

    def check_backend(self, result, document):
        directory = self.prepare()
        with tempfile.TemporaryDirectory(dir=directory) as temporary:
            path = Path(temporary) / "Document.lean"
            path.write_text(result.lean(), encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(directory))
            run = self.run([str(path)], env=env, cwd=ROOT)
        return run.stdout, run.returncode

    @staticmethod
    def read_output(report, output, status):
        pattern = re.compile(r"^.*?Document\.lean:(\d+):(\d+): (error|warning|info): (.*)$")
        def read_checked(message):
            data = json.loads(message[4:])
            data["type"] = source_names(data["type"])
            report.checked[data["name"]] = data

        def read_site(message):
            data = json.loads(message[8:])
            data["type"] = source_names(data["type"])
            if data["expected"]:
                data["expected"] = source_names(data["expected"])
            data["members"] = [(source_names(name), kind) for name, kind in data["members"]]
            if data["slots"] is not None:
                data["slots"] = [source_names(name) if name else None for name in data["slots"]]
            report.sites.append(data)

        errors = []
        current = None
        for line in output.splitlines():
            if line.startswith("DTL:"):
                read_checked(line)
                current = None
            elif line.startswith("DTLSITE:"):
                read_site(line)
                current = None
            elif match := pattern.match(line):
                number, col, severity, message = match.groups()
                current = None
                if severity == "error":
                    current = [int(number), int(col), message]
                    errors.append(current)
                elif severity == "info":
                    if message.startswith("DTLSITE:"):
                        read_site(message)
                    elif message.startswith("DTL:"):
                        read_checked(message)
            elif current is not None and not line.startswith("DTL"):
                current[2] += "\n" + line
        seen = set()
        origins = report.compilation.origins
        for number, column, message in errors:
            node = origins[number - 1] if number <= len(origins) else None
            if node and node.kind == "decl":
                token = node.args[0]
                report.checked.pop("DTLUser.d_" + token.text.encode().hex(), None)
            if ("unexpected backend axiom sorryAx" in message or
                    message.startswith("unknown constant")) and node and node.start in seen:
                continue
            start, end = (node.start, node.end) if node else (0, 1)
            if node and node.kind == "decl":
                start, end = node.args[0].start, node.args[0].end
            if number <= len(report.compilation.lines):
                span = Checker.source_span(report.compilation.lines[number - 1], column)
                if span:
                    start, end = span
            report.diagnostics.append(Diagnostic(start, end, source_names(message.rstrip())))
            if node:
                seen.add(node.start)
        if status and not errors:
            report.diagnostics.append(Diagnostic(0, 1, source_names(output.strip())))
        report.diagnostics.sort(key=lambda diagnostic: diagnostic.start)

    @staticmethod
    def source_span(line, column):
        stack = []
        markers = re.finditer(r"/-DTL:(?:(\d+):(\d+)|(end))-/", line)
        for marker in markers:
            if marker.start() > column:
                break
            if marker[3]:
                if stack:
                    stack.pop()
            else:
                stack.append((int(marker[1]), int(marker[2])))
        return stack[-1] if stack else None


class EditorChecker(Checker):
    """Keep the Lean import and the last document's command snapshots warm."""

    def __init__(self):
        super().__init__()
        self.worker = None

    def check_backend(self, result, document):
        if self.worker is None:
            env = dict(os.environ, LEAN_PATH=str(self.prepare()))
            self.worker = subprocess.Popen(
                [self.lean, "--run", str(BACKEND.with_name("Editor.lean"))],
                cwd=ROOT, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
            )
        request = json.dumps({"document": document, "source": result.lean()}, ensure_ascii=False)
        response = Queue()
        worker = self.worker

        def exchange():
            try:
                worker.stdin.write(request + "\n")
                worker.stdin.flush()
                response.put(worker.stdout.readline())
            except (OSError, ValueError) as exc:
                response.put(exc)

        # Time out both pipe writes and reads so a broken worker cannot stall the editor.
        exchange_thread = Thread(target=exchange)
        exchange_thread.start()
        try:
            line = response.get(timeout=60)
        except Empty as exc:
            worker.kill()
            exchange_thread.join()
            self.close()
            raise BackendError("Lean checking timed out") from exc
        exchange_thread.join()
        if isinstance(line, Exception):
            self.close()
            raise BackendError(f"Lean editor worker failed: {line}") from line
        try:
            reply = json.loads(line)
            return reply["output"], reply["status"]
        except (ValueError, KeyError, TypeError) as exc:
            self.close()
            detail = line.strip() or "no response"
            raise BackendError(f"Lean editor worker failed: {detail}") from exc

    def close(self):
        if self.worker is not None:
            worker, self.worker = self.worker, None
            worker.kill()
            worker.wait()
            worker.stdin.close()
            worker.stdout.close()
