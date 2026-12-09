from pathlib import Path
import unittest

from dtl.formatter import format_source
from dtl.syntax import Node, Parser, SourceError, Token


ROOT = Path(__file__).resolve().parent.parent


def without_spans(value):
    if isinstance(value, Node):
        return value.kind, without_spans(value.args)
    if isinstance(value, Token):
        return value.text
    if isinstance(value, (tuple, list)):
        return tuple(map(without_spans, value))
    return value


class SyntaxTests(unittest.TestCase):
    def parse(self, source):
        declarations, errors = Parser(source).file()
        self.assertFalse(errors, [str(error) for error in errors])
        return declarations

    def test_line_breaks_and_braces(self):
        source = """a = {x}
b = (x,
 )
c = (x // separator
 y)
d = { x: T = x
      (a, b) = c; a }
e = (x: T
     y: T)
f =
  (x) x
"""
        one, singleton, pair, block, record, function = [node.args[2] for node in self.parse(source)]
        self.assertEqual(one.kind, "grouped")
        self.assertEqual(singleton.kind, "tuple")
        self.assertEqual(len(singleton.args[0]), 1)
        self.assertEqual(len(pair.args[0]), 2)
        self.assertEqual([head.kind for head, _, _ in block.args[0]], ["name", "tuple"])
        self.assertEqual(block.args[1].kind, "name")
        self.assertEqual(record.kind, "tuple")
        self.assertEqual([part.kind for part in record.args[0]], ["typed", "typed"])
        self.assertEqual(function.kind, "function")

    def test_block_result_and_recovery(self):
        for body in ("{}", "{ field: value }", "struct {}", "{ x = value }", "{ let x = value; x }", "{ value; x = value }"):
            with self.subTest(body=body):
                declarations, errors = Parser(f"bad = {body}\ngood = value").file()
                self.assertEqual([item.args[0].text for item in declarations], ["good"])
                self.assertEqual(len(errors), 1)
                with self.assertRaises(SourceError):
                    format_source(f"bad = {body}")

    def test_tuple_prefix_and_grouped_calls(self):
        code = ("one = (x)\n"
                "lambda = (f)(x)\n"
                "call = {f}(x)\n"
                "tuple_match = match (x) { (f) => f }\n"
                "polymorphic = <A: Type>(x: A) A :: x\n")
        declarations = self.parse(code)
        self.assertEqual([node.args[2].kind for node in declarations],
                         ["tuple", "function", "call", "match", "function"])
        formatted = format_source(code)
        self.assertIn("lambda = (f) (x)", formatted)
        self.assertIn("call = { f }(x)", formatted)
        self.assertEqual(without_spans(declarations), without_spans(self.parse(formatted)))
        for expr in ("(x: T) => x", "{ -> x }", "x as T"):
            self.assertTrue(Parser(f"bad = {expr}").file()[1])

    def test_indentation_only_informs_delimiter_diagnostics(self):
        aligned = "value = call(\n  argument\n)\n"
        shifted = "  value = call(\nargument\n      )\n"
        self.assertEqual(without_spans(self.parse(aligned)), without_spans(self.parse(shifted)))
        _, errors = Parser("  value = call(\n  argument\n}\n").file()
        self.assertIn("line 1, column 15", str(errors[0]))
        self.assertIn("check the indentation", str(errors[0]))

    def test_formatter_moves_first_item_and_closer_without_hanging_indent(self):
        source = "  result : T=long_name(first // keep this\r\n           second)\r\n"
        expected = "result: T = long_name(\r\n  first // keep this\r\n  second\r\n)\r\n"
        self.assertEqual(format_source(source), expected)
        self.assertEqual(format_source(expected), expected)
        self.assertEqual(without_spans(self.parse(source)), without_spans(self.parse(expected)))

    def test_formatter_round_trips_the_source_corpus(self):
        for path in [*sorted((ROOT / "tests" / "fixtures").glob("*.dt")), ROOT / "usercode.dt"]:
            with self.subTest(path=path.name):
                source = path.read_text()
                formatted = format_source(source)
                self.assertEqual(format_source(formatted), formatted)
                self.assertEqual(without_spans(self.parse(source)), without_spans(self.parse(formatted)))
