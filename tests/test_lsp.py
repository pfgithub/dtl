import json
import pathlib
import queue
import subprocess
import threading
import time
import unittest

from dtl.lsp import position


ROOT = pathlib.Path(__file__).resolve().parent.parent
URI = "file:///first.dt"
SECOND = "file:///second.dt"
SOURCE = """// 🐚 source positions
𝔽: Prop = enum { intro };
true: 𝔽 = .intro;
Box = <P: Prop> Prop :: struct (proof: P);
boxed: Box<𝔽> = (proof: true);
id = <P: Prop> (p: P) p;
shadow = (x: 𝔽) (x: 𝔽) x;
assume: 𝔽 = axiom;
use = boxed.proof;
named: (head: 𝔽, fallback: 𝔽) = (true, true);
use_named = named.fallback;
Nat: Type = enum { zero, succ: Nat };
Eq = <A: Type, a: A> enum (b: A): Prop { refl: Eq<A,a>(a) };
same: Eq<Nat,.zero>(.zero) = .refl;
iter = (n: Nat) Nat :: match n {
    .zero => .zero,
    .succ(k) with (ih) => .succ(ih),
};
Exists = <A: Type, P: (A) Prop> Prop :: enum { intro: (a: A, P(a)) };
consume = <A: Type,P: (A) Prop,R: Prop> (e: Exists<A,P>, f: (a: A, h: P(a)) R) R :: match e {
        .intro(witness,proof) => f(witness,proof),
    };
"""


class Client:
    def __init__(self):
        self.proc = subprocess.Popen([str(ROOT / "dt"), "lsp", "--stdio"], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=ROOT)
        self.messages = queue.Queue()
        self.previous = []
        self.counter = 0
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        stream = self.proc.stdout
        while line := stream.readline():
            try:
                size = int(line.split(b":", 1)[1])
                while stream.readline() not in (b"\r\n", b"", b"\n"):
                    pass
                self.messages.put(json.loads(stream.read(size)))
            except (IndexError, ValueError):
                break

    def send(self, method, params=None, request=False):
        payload = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            payload["params"] = params
        if request:
            self.counter += 1
            payload["id"] = self.counter
        data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.proc.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.proc.stdin.flush()
        return self.counter

    def find(self, check):
        deadline = time.monotonic() + 30
        for i, message in enumerate(self.previous):
            if check(message):
                return self.previous.pop(i)
        while time.monotonic() < deadline:
            try:
                message = self.messages.get(timeout=max(0, deadline - time.monotonic()))
            except queue.Empty:
                break
            if check(message):
                return message
            self.previous.append(message)
        raise AssertionError(f"no matching LSP message; received {self.previous}")

    def request(self, method, params=None):
        id_ = self.send(method, params, request=True)
        response = self.find(lambda m: m.get("id") == id_)
        if "error" in response:
            raise AssertionError(response["error"])
        return response["result"]

    def update(self, text, version=1, uri=URI):
        if version == 1:
            self.send("textDocument/didOpen", {"textDocument": {
                "uri": uri, "languageId": "dtl", "version": version, "text": text}})
        else:
            self.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": version},
                      "contentChanges": [{"text": text}]})

    def diagnostics(self, version=1, uri=URI):
        message = self.find(lambda m: m.get("method") == "textDocument/publishDiagnostics"
                            and m["params"]["version"] == version and m["params"]["uri"] == uri)
        return message["params"]["diagnostics"]

    def at(self, method, text, cursor, uri=URI):
        return self.request(f"textDocument/{method}", {"textDocument": {"uri": uri},
                            "position": position(text, cursor)})

    def close(self):
        try:
            self.request("shutdown")
            self.send("exit")
            self.proc.wait(timeout=10)
        finally:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait(timeout=10)
            for stream in (self.proc.stdin, self.proc.stdout, self.proc.stderr):
                stream.close()


class EditorTests(unittest.TestCase):
    def test_sorry_keeps_proof_types_available(self):
        c = Client()
        self.addCleanup(c.close)
        c.request("initialize", {"capabilities": {}})
        source = """False: Prop = enum {}
proof: False = {
    first: False = sorry
    sorry
}
use = proof
"""
        c.update(source)
        self.assertEqual(c.diagnostics(), [])
        hole = c.at("hover", source, source.index("sorry") + 1)
        self.assertIn("sorry: False", hole["contents"]["value"])
        ref = c.at("hover", source, source.rindex("proof") + 1)
        self.assertIn("proof: False", ref["contents"]["value"])
        self.assertIn("Source assumptions: `sorry`", ref["contents"]["value"])

    def test_incremental_edits_invalidate_dependent_diagnostics(self):
        c = Client()
        self.addCleanup(c.close)
        capabilities = c.request("initialize", {"capabilities": {}})["capabilities"]
        self.assertEqual(capabilities["textDocumentSync"]["change"], 2)
        source = "𝔽: Prop = enum { intro };\r\nproof: 𝔽 = .intro;\r\n"
        c.update(source)
        self.assertEqual(c.diagnostics(), [])

        # The second range is relative to the text produced by the first change.
        def edit(version, changes):
            c.send("textDocument/didChange", {
                "textDocument": {"uri": URI, "version": version},
                "contentChanges": changes,
            })

        def span(line, start, end):
            return {"start": {"line": line, "character": start},
                    "end": {"line": line, "character": end}}

        edit(2, [{"range": span(0, 0, 0), "text": "// 🐚\r\n"},
                 {"range": span(1, 18, 23), "text": "other"}])
        diagnostics = c.diagnostics(2)
        self.assertEqual(len(diagnostics), 1, diagnostics)
        self.assertIn("unknown constructor", diagnostics[0]["message"])
        self.assertEqual(diagnostics[0]["range"], span(2, 12, 18))

        edit(3, [{"range": span(2, 13, 18), "text": "other"}])
        self.assertEqual(c.diagnostics(3), [])
        repaired = "// 🐚\r\n" + source.replace("intro", "other")
        definition = c.at("definition", repaired, repaired.index(".other") + 1)
        self.assertEqual(definition["range"], span(1, 18, 23))

    def test_format_unsaved_document(self):
        c = Client()
        self.addCleanup(c.close)
        capabilities = c.request("initialize", {"capabilities": {}})["capabilities"]
        self.assertTrue(capabilities["documentFormattingProvider"])
        params = {"textDocument": {"uri": URI}, "options": {"tabSize": 4, "insertSpaces": False}}
        source = 'exercise= {\n sorry\n} // 🐚'
        c.update(source)
        self.assertEqual(c.request("textDocument/formatting", params), [{
            "range": {"start": {"line": 0, "character": 0}, "end": position(source, len(source))},
            "newText": 'exercise = {\n\tsorry\n} // 🐚\n',
        }])
        c.update("exercise = {", 2)
        self.assertEqual(c.request("textDocument/formatting", params), [])

    def test_interactive_document_lifecycle(self):
        c = Client()
        self.addCleanup(c.close)
        capabilities = c.request("initialize", {"capabilities": {}})["capabilities"]
        self.assertEqual(capabilities["positionEncoding"], "utf-16")
        c.send("initialized", {})

        c.update("", uri=SECOND)
        self.assertFalse(c.diagnostics(uri=SECOND))
        empty = c.at("completion", "", 0, uri=SECOND)
        self.assertIn("Prop", [item["label"] for item in empty])
        self.assertNotIn("True", [item["label"] for item in empty])

        c.update(SOURCE)
        self.assertFalse(c.diagnostics())
        hover = c.at("hover", SOURCE, SOURCE.index("id ="))
        self.assertIn("<P: Prop> (p: P) P", hover["contents"]["value"])
        p_hover = c.at("hover", SOURCE, SOURCE.index("p: P"))
        self.assertIn("p: P", p_hover["contents"]["value"])
        axiom = c.at("hover", SOURCE, SOURCE.index("assume"))
        self.assertIn("Explicit source axiom", axiom["contents"]["value"])
        ih_hover = c.at("hover", SOURCE, SOURCE.index("ih)"))
        self.assertIn("ih: Nat", ih_hover["contents"]["value"])
        proof_hover = c.at("hover", SOURCE, SOURCE.index("proof) => f"))
        self.assertIn("proof: P(witness)", proof_hover["contents"]["value"])

        shadow_ref = SOURCE.index(") x;") + 2
        inner_bind = SOURCE.index("(x: 𝔽)", SOURCE.index("(x: 𝔽)") + 1) + 1
        definition = c.at("definition", SOURCE, shadow_ref)
        self.assertEqual(definition["range"]["start"], position(SOURCE, inner_bind))
        unicode_ref = SOURCE.index("true: 𝔽") + len("true: ")
        definition = c.at("definition", SOURCE, unicode_ref)
        self.assertEqual(definition["range"]["end"]["character"], 2)
        intro = SOURCE.index(".intro") + 1
        definition = c.at("definition", SOURCE, intro)
        self.assertEqual(definition["range"]["start"], position(SOURCE, SOURCE.index("intro")))
        proj = SOURCE.index("boxed.proof") + len("boxed.")
        definition = c.at("definition", SOURCE, proj)
        self.assertEqual(definition["range"]["start"], position(SOURCE, SOURCE.index("proof: P")))
        named_proj = SOURCE.index(".fallback") + 1
        definition = c.at("definition", SOURCE, named_proj)
        self.assertEqual(definition["range"]["start"], position(SOURCE, SOURCE.index("fallback: 𝔽")))
        for cursor, expected in ((intro, "intro"), (proj, "proof"),
                                 (SOURCE.index(".refl") + 1, "refl")):
            items = c.at("completion", SOURCE, cursor)
            self.assertEqual([p["label"] for p in items], [expected])
        self.assertEqual([item["label"] for item in c.at("completion", SOURCE, named_proj)],
                         ["head", "fallback"])

        record = SOURCE.index("(proof: true)") + len("(")
        self.assertNotIn("proof", [item["label"] for item in c.at("completion", SOURCE, record)])
        self.assertIn("x", [item["label"] for item in c.at("completion", SOURCE, shadow_ref)])
        self.assertNotIn("Classical", [item["label"] for item in c.at("completion", SOURCE, shadow_ref)])

        broken = SOURCE + "bad: Nat | Nat = .zero;"
        c.update(broken, 2)
        diagnostics = c.diagnostics(2)
        self.assertTrue(any("ambiguous sum" in d["message"] for d in diagnostics), diagnostics)
        c.update(broken, 3)
        c.update(SOURCE, 4)
        self.assertFalse(c.diagnostics(4))
        self.assertFalse(any(m.get("params", {}).get("version") == 3 for m in c.previous))
        incomplete = SOURCE + "fresh: 𝔽 = ."
        c.update(incomplete, 5)
        self.assertTrue(c.diagnostics(5))
        self.assertEqual([item["label"] for item in c.at("completion", incomplete, len(incomplete))],
                         ["intro"])

        incomplete_record = SOURCE + "fresh: Box<𝔽> = ();\n"
        incomplete_pair = "fresh_pair: (first: 𝔽, second: 𝔽) = (true, );"
        incomplete_record += incomplete_pair
        c.update(incomplete_record, 6)
        self.assertTrue(c.diagnostics(6))
        fields = c.at("completion", incomplete_record, incomplete_record.index("= ();") + len("= ("))
        self.assertEqual([item["label"] for item in fields], ["proof"])
        fields = c.at("completion", incomplete_record, incomplete_record.rindex(")"))
        self.assertEqual([item["label"] for item in fields], ["second"])

        witness = "fresh: Exists<Nat,(a) Eq<Nat,.zero>(a)> = .intro(.succ(.zero), .refl);"
        c.update(SOURCE + witness, 7)
        self.assertTrue(any("constructor has type" in d["message"] for d in c.diagnostics(7)))
        c.update(SOURCE + witness.replace(".succ(.zero)", ".zero"), 8)
        self.assertFalse(c.diagnostics(8))

        c.update("bad: 𝔽 = .intro;", 2, SECOND)
        self.assertTrue(any("unknown name" in d["message"] for d in c.diagnostics(2, SECOND)))
        c.send("textDocument/didClose", {"textDocument": {"uri": SECOND}})
        self.assertFalse(c.diagnostics(2, SECOND))
