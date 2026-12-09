"""Single-document language services over standard LSP stdio framing."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
import re
import sys
from threading import Lock, RLock, Timer

from .checker import Analysis, BackendError, Diagnostic, EditorChecker, source_names
from .compiler import Compiler, global_name
from .formatter import CONTINUATIONS, format_source
from .syntax import IDENT, KEYWORDS, PAIRS, Parser, SourceError, Token


PRIMITIVES = sorted(KEYWORDS)
LINE_BREAK = re.compile(r"\r\n|[\r\n]")


def position(text, offset):
    offset = min(max(offset, 0), len(text))
    line = before = 0
    for line, match in enumerate(LINE_BREAK.finditer(text, 0, offset), 1):
        before = match.end()
    return {"line": line, "character": len(text[before:offset].encode("utf-16-le")) // 2}


def offset(text, pos):
    character = i = 0
    breaks = LINE_BREAK.finditer(text)
    for _ in range(pos["line"]):
        match = next(breaks, None)
        if match is None:
            return len(text)
        i = match.end()
    while i < len(text) and text[i] not in "\r\n" and character < pos["character"]:
        character += 2 if ord(text[i]) > 0xffff else 1
        i += 1
    return i


def range_at(text, start, end):
    return {"start": position(text, start), "end": position(text, end)}


def apply_changes(text, changes):
    for change in changes:
        if span := change.get("range"):
            start = offset(text, span["start"])
            end = offset(text, span["end"])
            text = text[:start] + change["text"] + text[end:]
        else:
            text = change["text"]
    return text


def contains(item, cursor):
    return item["start"] <= cursor <= item["end"]


def source_item(text, kind, detail=None, sort=None):
    item = {"label": text, "kind": kind}
    if detail:
        item["detail"] = detail
    if sort:
        item["sortText"] = sort + text
    return item


@dataclass
class Document:
    text: str
    version: int
    timer: Timer | None = None
    analysis: Analysis | None = None
    requests: list = field(default_factory=list)


class Server:
    def __init__(self, reader, writer, checker=None):
        self.reader = reader
        self.writer = writer
        self.checker = checker or EditorChecker()
        self.documents = {}
        self.state = RLock()
        self.output = Lock()
        self.executor = ThreadPoolExecutor(max_workers=1)
        self.shutdown_requested = False
        self.exiting = False

    def send(self, body):
        data = json.dumps({"jsonrpc": "2.0", **body}, ensure_ascii=False).encode("utf-8")
        header = f"Content-Length: {len(data)}\r\n\r\n".encode("ascii")
        with self.output:
            self.writer.write(header + data)
            self.writer.flush()

    def receive(self):
        headers = {}
        while line := self.reader.readline():
            if line in (b"\n", b"\r\n"):
                size = int(headers.get(b"content-length", b"0"))
                return json.loads(self.reader.read(size)) if size else None
            key, value = line.split(b":", 1)
            headers[key.lower()] = value.strip()
        return None

    def reply(self, req, result):
        self.send({"id": req, "result": result})

    def error(self, req, code, message):
        self.send({"id": req, "error": {"code": code, "message": message}})

    def publish(self, uri, version, diagnostics):
        self.send({"method": "textDocument/publishDiagnostics",
                   "params": {"uri": uri, "version": version, "diagnostics": diagnostics}})

    def supersede(self, document):
        if document.timer:
            document.timer.cancel()
        for req, _, _ in document.requests:
            self.error(req, -32801, "The document changed")
        document.requests.clear()

    def update(self, uri, version, text):
        with self.state:
            if old := self.documents.get(uri):
                if version <= old.version:
                    return
                self.supersede(old)
            current = Document(text, version)
            self.documents[uri] = current
            current.timer = Timer(0.075, self.start, args=(uri, current))
            current.timer.daemon = True
            current.timer.start()

    def start(self, uri, document):
        with self.state:
            if self.documents.get(uri) is document and not self.exiting:
                self.executor.submit(self.analyze, uri, document)

    def analyze(self, uri, document):
        with self.state:
            if self.documents.get(uri) is not document or self.exiting:
                return
        try:
            report = self.checker.check(document.text, editor=True, document=uri)
        except (BackendError, OSError, ValueError) as exc:
            report = Analysis(Compiler(document.text, editor=True).compile())
            report.diagnostics.append(Diagnostic(0, 0, str(exc)))
        diagnostics = [{"range": range_at(document.text, issue.start, issue.end),
                        "severity": 1, "source": "dtl", "message": issue.message}
                       for issue in report.diagnostics]
        with self.state:
            if self.documents.get(uri) is not document or self.exiting:
                return
            document.analysis = report
            requests = document.requests.copy()
            document.requests.clear()
            self.publish(uri, document.version, diagnostics)
        for req, method, params in requests:
            self.respond(req, method, params, uri, document)

    def respond(self, req, method, params, uri, document):
        with self.state:
            if self.documents.get(uri) is not document or self.exiting:
                if not self.exiting:
                    self.error(req, -32801, "The document changed")
                return
        cursor = offset(document.text, params["position"])
        if method == "textDocument/completion":
            result = self.complete(document, cursor)
        elif method == "textDocument/hover":
            result = self.hover(document, cursor)
        else:
            result = self.definition(uri, document, cursor)
        with self.state:
            if self.documents.get(uri) is document and not self.exiting:
                self.reply(req, result)
            elif not self.exiting:
                self.error(req, -32801, "The document changed")

    @staticmethod
    def symbol_at(report, cursor):
        candidates = [(token, symbol) for token, symbol in report.compilation.references
                      if token.start <= cursor <= token.end]
        candidates.extend((symbol.token, symbol) for symbol in report.compilation.symbols
                          if symbol.token.start <= cursor <= symbol.token.end)
        for site in report.sites:
            if site["symbol"] and contains(site, cursor):
                target = next((s for s in report.compilation.symbols
                               if s.backend == site["symbol"]), None)
                if target:
                    candidates.append((Token(target.token.text, site["start"], site["end"]), target))
        if candidates:
            return min(candidates, key=lambda pair: pair[0].end - pair[0].start)
        return None, None

    @staticmethod
    def narrow_sites(report, cursor):
        return sorted((site for site in report.sites if contains(site, cursor)),
                      key=lambda site: (site["end"] - site["start"], site["symbol"] is None))

    def hover(self, document, cursor):
        report = document.analysis
        token, symbol = self.symbol_at(report, cursor)
        sites = self.narrow_sites(report, cursor)
        site = sites[0] if sites else None
        if token is not None:
            exact = [s for s in sites if s["start"] == token.start and s["end"] == token.end]
            site = exact[0] if exact else None
        data = report.checked.get(symbol.backend) if symbol else None
        if symbol and not site:
            site = next((s for s in report.sites if s["start"] == symbol.token.start
                         and s["end"] == symbol.token.end), None)
        if symbol and not site and symbol.kind in ("field", "constructor"):
            site = next((s for s in report.sites if s["symbol"] == symbol.backend), None)
        if not token and not site:
            return None
        ty = site["type"] if site else data["type"] if data else None
        label = token.text if token else document.text[site["start"]:site["end"]]
        start, stop = (token.start, token.end) if token else (site["start"], site["end"])
        if ty:
            text = f"```dtl\n{label}: {ty}\n```"
        else:
            text = f"`{label}`\n\nType information is unavailable."
        if symbol and symbol.kind == "axiom" and data:
            text += "\n\nExplicit source axiom."
        if data and data["axioms"]:
            deps = ", ".join(f"`{source_names(name)}`" for name in data["axioms"])
            text += f"\n\nSource assumptions: {deps}"
        if site and not data:
            enclosing = next((n for n in report.compilation.origins
                              if n and n.kind == "decl" and n.start <= start <= n.end), None)
            if enclosing:
                if global_name(enclosing.args[0].text) not in report.checked:
                    text += "\n\nThe enclosing declaration has a diagnostic."
        return {"contents": {"kind": "markdown", "value": text},
                "range": range_at(document.text, start, stop)}

    def definition(self, uri, document, cursor):
        _, symbol = self.symbol_at(document.analysis, cursor)
        if not symbol:
            return None
        return {"uri": uri, "range": range_at(document.text, symbol.token.start, symbol.token.end)}

    def dot_context(self, document, cursor, match):
        text = document.text
        start = match.start() + 1
        sites = self.narrow_sites(document.analysis, cursor)
        for site in sites:
            if site["start"] == start and site["members"]:
                return site["members"]
        replacement = "dtlCompletionProbe"
        end = cursor
        while end < len(text) and re.match(r"\w", text[end]):
            end += 1
        modified = text[:start] + replacement + text[end:]
        # An unfinished last declaration may lack its closing delimiter.
        if end == len(text):
            modified = close_context(modified)
        try:
            overlay = self.checker.check(modified, editor=True)
        except (BackendError, OSError, ValueError):
            return []
        for site in self.narrow_sites(overlay, start):
            if site["start"] == start and site["members"]:
                return site["members"]
        return []

    @staticmethod
    def tuple_label(text, cursor, site):
        parser = Parser(text)
        start, end = site["start"], site["end"]
        opening = next(token for token in parser.tokens if token.start == start)
        index = 0
        previous = ""
        entry_start = start + 1
        for token in parser.tokens:
            if token.start >= cursor:
                break
            if parser.layout.enclosing.get(token.start) != opening:
                continue
            if token.text == "," or (token.text == "\n" and previous and previous not in CONTINUATIONS):
                index += 1
                entry_start = token.end
                previous = ""
            elif token.text != "\n":
                previous = token.text
        if index >= len(site["slots"]) or not re.fullmatch(r"\s*\w*", text[entry_start:cursor]):
            return None
        if re.match(rf"\s*{IDENT}\s*:(?!:)", text[entry_start:end]):
            return None
        return site["slots"][index]

    def complete(self, document, cursor):
        report = document.analysis
        text = document.text
        if dot := re.search(r"\.(?:\w*)$", text[:cursor]):
            items = self.dot_context(document, cursor, dot)
            return [source_item(name, 4 if kind == "constructor" else 5)
                    for name, kind in items]
        sites = self.narrow_sites(report, cursor)
        product = next((s for s in sites if s["slots"] and text[s["start"]:s["start"] + 1] == "("), None)
        if product and (label := self.tuple_label(text, cursor, product)):
            return [dict(source_item(label, 5), insertText=f"{label}: ")]
        enclosing = [(a, b, symbols) for a, b, symbols in report.compilation.scopes if a <= cursor <= b]
        local = min(enclosing, key=lambda span: span[1] - span[0])[2] if enclosing else ()
        current = next((n for n in report.compilation.origins
                        if n and n.kind == "decl" and n.start <= cursor <= n.end), None)
        before = current.start if current else cursor
        seen = set()
        candidates = []
        expected = next((s["expected"] for s in sites if s["expected"]), None)
        for symbol in (*local, *report.compilation.symbols):
            name = symbol.token.text
            if name in seen:
                continue
            if symbol.kind == "local":
                if symbol not in local or symbol.token.start > cursor:
                    continue
                site = next((s for s in report.sites if s["start"] == symbol.token.start
                             and s["end"] == symbol.token.end), None)
                ty = site["type"] if site else None
            else:
                if symbol.token.start >= before or symbol.backend not in report.checked:
                    continue
                ty = report.checked[symbol.backend]["type"]
            seen.add(name)
            candidates.append(source_item(name, 6, ty, "0" if ty and ty == expected else "1"))
        return candidates + [source_item(keyword, 14, sort="2") for keyword in PRIMITIVES]

    def dispatch(self, message):
        method = message.get("method")
        req = message.get("id")
        params = message.get("params") or {}
        if method == "initialize":
            self.reply(req, {"serverInfo": {"name": "DTL"},
                            "capabilities": {"textDocumentSync": {"openClose": True, "change": 2},
                                             "positionEncoding": "utf-16", "hoverProvider": True,
                                             "documentFormattingProvider": True,
                                             "definitionProvider": True,
                                             "completionProvider": {"triggerCharacters": ["."]}}})
        elif method == "initialized":
            pass
        elif method == "shutdown":
            self.shutdown_requested = True
            self.reply(req, None)
        elif method == "exit":
            self.exiting = True
        elif method == "textDocument/didOpen":
            doc = params["textDocument"]
            self.update(doc["uri"], doc["version"], doc["text"])
        elif method == "textDocument/didChange":
            doc = params["textDocument"]
            uri, version = doc["uri"], doc["version"]
            changes = params.get("contentChanges", [])
            with self.state:
                current = self.documents.get(uri)
                if current is not None and version > current.version and changes:
                    self.update(uri, version, apply_changes(current.text, changes))
        elif method == "textDocument/didClose":
            uri = params["textDocument"]["uri"]
            with self.state:
                if doc := self.documents.pop(uri, None):
                    self.supersede(doc)
                    self.publish(uri, doc.version, [])
        elif method == "$/cancelRequest":
            with self.state:
                for doc in self.documents.values():
                    doc.requests[:] = [p for p in doc.requests if p[0] != params["id"]]
        elif method == "textDocument/formatting":
            with self.state:
                doc = self.documents.get(params["textDocument"]["uri"])
            edits = []
            if doc is not None:
                options = params.get("options", {})
                indent = " " * options.get("tabSize", 2) if options.get("insertSpaces", True) else "\t"
                try:
                    formatted = format_source(doc.text, indent)
                except SourceError:
                    pass
                else:
                    if formatted != doc.text:
                        edits.append({"range": range_at(doc.text, 0, len(doc.text)), "newText": formatted})
            self.reply(req, edits)
        elif method in ("textDocument/hover", "textDocument/completion", "textDocument/definition"):
            uri = params["textDocument"]["uri"]
            with self.state:
                doc = self.documents.get(uri)
                if doc is None:
                    self.reply(req, None)
                elif doc.analysis is None:
                    doc.requests.append((req, method, params))
                else:
                    self.executor.submit(self.respond, req, method, params, uri, doc)
        elif req is not None:
            self.error(req, -32601, "Method not found")

    def run(self):
        try:
            while not self.exiting and (message := self.receive()) is not None:
                self.dispatch(message)
        finally:
            with self.state:
                self.exiting = True
                for doc in self.documents.values():
                    if doc.timer:
                        doc.timer.cancel()
            self.executor.shutdown(cancel_futures=True)
            if isinstance(self.checker, EditorChecker):
                self.checker.close()
        return 0 if self.shutdown_requested else 1


def close_context(text):
    enclosing = Parser(text).layout.enclosing
    closers = []
    start = len(text)
    while (opening := enclosing.get(start)) is not None:
        closers.append(PAIRS[opening.text])
        start = opening.start
    return text + "".join(closers)


def serve():
    return Server(sys.stdin.buffer, sys.stdout.buffer).run()
