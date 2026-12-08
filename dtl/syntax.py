"""Lossless scanning and source-spanned recursive descent for DTL."""

from dataclasses import dataclass
from functools import cached_property
import re


@dataclass(frozen=True)
class Token:
    text: str
    start: int
    end: int


@dataclass(frozen=True)
class Node:
    kind: str
    start: int
    end: int
    args: tuple


@dataclass
class DelimiterLayout:
    multiline_openers: set
    multiline_closers: set
    enclosing: dict


class SourceError(Exception):
    def __init__(self, message, start, end=None):
        super().__init__(message)
        self.start = start
        self.end = start + 1 if end is None else end


IDENT = r"(?:[^\W\d]|_)(?:\w)*"
KEYWORDS = frozenset("""
    Prop Type Sort universe enum struct mutual match motive with and respect
    quotient axiom sorry
""".split())
NEWLINE = "\n"
PAIRS = {"(": ")", "{": "}", "<": ">"}
CLOSERS = frozenset(PAIRS.values())
TOKEN = re.compile(rf"//[^\r\n]*|\r\n|[\r\n]|[^\S\r\n]+|=>|::|{IDENT}|[0-9]+|.", re.UNICODE)


def scan(source):
    return [Token(m[0], m.start(), m.end()) for m in TOKEN.finditer(source)]


def syntax_tokens(tokens, size):
    for token in tokens:
        if token.text.startswith(("\r", "\n")):
            yield Token(NEWLINE, token.start, token.end)
        elif not token.text.isspace() and not token.text.startswith("//"):
            yield token
    yield Token("", size, size)


class Parser:
    def __init__(self, source):
        self.source = source
        self.source_tokens = scan(source)
        self.tokens = list(syntax_tokens(self.source_tokens, len(source)))
        self.i = 0
        self.function_bodies = set()

    @cached_property
    def layout(self):
        """Index concrete delimiter groups and their parents, independent of indentation."""
        layout = DelimiterLayout(set(), set(), {})
        stack = []
        line = 0
        for token in self.tokens:
            if stack:
                layout.enclosing[token.start] = stack[-1][0]
            if token.text in PAIRS:
                stack.append((token, line))
            elif stack and PAIRS[stack[-1][0].text] == token.text:
                opening, first_line = stack.pop()
                if line != first_line:
                    layout.multiline_openers.add(opening.start)
                    layout.multiline_closers.add(token.start)
            elif token.text == NEWLINE:
                line += 1
        return layout

    @property
    def token(self):
        return self.tokens[self.i]

    def at(self, text):
        return self.token.text == text

    def take(self):
        token = self.token
        if not token.text:
            self.fail("unexpected end of file")
        self.i += 1
        return token

    def accept(self, text):
        return self.take() if self.at(text) else None

    def need(self, text):
        if not self.at(text):
            if text in CLOSERS:
                self.missing_close(text)
            self.fail(f"expected {text!r}")
        return self.take()

    def newlines(self):
        start = self.i
        while self.accept(NEWLINE):
            pass
        return self.i != start

    def accept_after_lines(self, text):
        start = self.i
        self.newlines()
        if token := self.accept(text):
            return token
        self.i = start
        return None

    def missing_close(self, closing):
        opening = self.layout.enclosing.get(self.token.start)
        if opening is None or PAIRS[opening.text] != closing:
            self.fail(f"expected {closing!r}")
        prefix = re.split(r"\r\n|[\r\n]", self.source[:opening.start])
        message = (f"expected {closing!r} to close {opening.text!r} "
                   f"from line {len(prefix)}, column {len(prefix[-1]) + 1}")
        if self.token.text in CLOSERS:
            current = re.split(r"\r\n|[\r\n]", self.source[:self.token.start])[-1]
            indent = re.match(r"[ \t]*", prefix[-1]).group()
            if not current.strip(" \t") and current != indent:
                message += f" (check the indentation of {self.token.text!r})"
        self.fail(message)

    def fail(self, message):
        raise SourceError(message, self.token.start, self.token.end)

    def name(self, wildcard=False):
        if (not re.fullmatch(IDENT, self.token.text) or self.token.text in KEYWORDS
                or (self.at("_") and not wildcard)):
            self.fail("expected an identifier")
        return self.take()

    def node(self, kind, start, *args):
        return Node(kind, start, self.tokens[self.i - 1].end, args)

    def series(self, closing, item, first=()):
        values = list(first)
        if not values:
            self.newlines()
            if self.accept(closing):
                return (), False
            if self.token.text in CLOSERS or not self.token.text:
                self.missing_close(closing)
            values.append(item())
        while True:
            comma = bool(self.accept(","))
            newline = self.newlines()
            if self.accept(closing):
                return tuple(values), comma
            if not (comma or newline) or self.token.text in CLOSERS or not self.token.text:
                self.missing_close(closing)
            values.append(item())

    def statement_end(self, closing=""):
        if self.accept(";"):
            self.newlines()
        elif not self.newlines() and not self.at(closing):
            self.fail("expected a newline or ';'")

    def recover(self, origin):
        stack = []
        failure = self.i
        self.i = origin
        while self.token.text:
            text = self.take().text
            if text in PAIRS:
                stack.append(PAIRS[text])
            elif stack and text == stack[-1]:
                stack.pop()
            if self.i > failure and not stack and text in (";", NEWLINE):
                return

    def file(self):
        items, errors = [], []
        self.newlines()
        while self.token.text:
            origin = self.i
            try:
                if token := self.accept("universe"):
                    names = [self.name()]
                    while self.accept(","):
                        self.newlines()
                        if self.at(";"):
                            break
                        names.append(self.name())
                    item = self.node("universe", token.start, tuple(names))
                elif token := self.accept("mutual"):
                    self.newlines()
                    self.need("{")
                    self.newlines()
                    declarations = []
                    while not self.at("}"):
                        if not self.token.text or self.token.text in CLOSERS:
                            self.missing_close("}")
                        decl = self.declaration()
                        self.statement_end("}")
                        declarations.append(decl)
                    self.need("}")
                    if not declarations:
                        raise SourceError("empty mutual declaration", token.start)
                    item = self.node("mutual", token.start, tuple(declarations))
                else:
                    item = self.declaration()
                self.statement_end()
                items.append(item)
            except SourceError as error:
                errors.append(error)
                self.recover(origin)
                self.newlines()
        return items, errors

    def declaration(self):
        name = self.name()
        if self.accept("."):
            part = self.name()
            name = Token(f"{name.text}.{part.text}", name.start, part.end)
        annotation = self.annotation()
        value = self.binding_value(allow_axiom=True)
        return self.node("decl", name.start, name, annotation, value)

    def annotation(self, typed=False):
        if self.accept(":"):
            self.newlines()
            return self.expr(typed=typed)
        return None

    def binding_value(self, allow_axiom=False):
        self.need("=")
        self.newlines()
        if allow_axiom and (token := self.accept("axiom")):
            return self.node("axiom", token.start)
        return self.expr()

    def expr(self, functions=True, typed=False, ascription=True, union=True, stop_brace=False):
        head = self.postfix(functions, stop_brace)
        while union and self.accept("|"):
            self.newlines()
            right = self.expr(functions, ascription=False, union=False, stop_brace=stop_brace)
            head = self.node("sum", head.start, head, right)
        if ascription and self.accept("::"):
            self.newlines()
            value = self.expr(functions, stop_brace=stop_brace)
            head = self.node("ascription", head.start, head, value)
        if typed and self.accept(":"):
            self.newlines()
            return self.node("typed", head.start, head, self.expr(stop_brace=stop_brace))
        return head

    def starts_body(self, stop_brace):
        text = self.token.text
        if text == "{":
            return not stop_brace
        return text in ("(", "<", ".", "Prop", "Type", "Sort", "enum", "struct",
                        "match", "quotient", "sorry") or (
            text not in KEYWORDS and re.fullmatch(IDENT, text) is not None)

    def postfix(self, functions, stop_brace):
        head = self.primary()
        if functions and head.kind in ("tuple", "group") and self.starts_body(stop_brace):
            self.function_bodies.add(self.token.start)
            body = self.expr(stop_brace=stop_brace)
            return self.node("function", head.start, head, body)
        while True:
            if token := self.accept("("):
                args, _ = self.series(")", lambda: self.expr(typed=True))
                value = self.node("tuple", token.start, args)
                head = self.node("call", head.start, head, value)
            elif self.accept("<"):
                args, _ = self.series(">", self.expr)
                head = self.node("implicit", head.start, head, args)
            elif self.accept("@"):
                self.need("<")
                levels, _ = self.series(">", self.level)
                head = self.node("levels", head.start, head, levels)
            elif self.accept("."):
                self.newlines()
                head = self.node("proj", head.start, head, self.name())
            else:
                return head

    def level(self):
        token = self.take()
        if re.fullmatch(r"[0-9]+", token.text):
            return self.node("number", token.start, token.text)
        if token.text in ("succ", "max", "imax") and self.accept("("):
            args, _ = self.series(")", self.level)
            if len(args) != (1 if token.text == "succ" else 2):
                raise SourceError(f"wrong arity for {token.text}", token.start, token.end)
            return self.node("levelop", token.start, token.text, args)
        if not re.fullmatch(IDENT, token.text) or token.text in KEYWORDS:
            raise SourceError("expected universe level", token.start, token.end)
        return self.node("levelname", token.start, token)

    def primary(self):
        token = self.take()
        if token.text in ("Prop", "Type", "Sort"):
            level = None
            if token.text != "Prop" and self.accept("<"):
                self.newlines()
                level = self.level()
                self.newlines()
                self.need(">")
            if token.text == "Sort" and level is None:
                self.fail("Sort requires a universe level")
            return self.node("sort", token.start, token.text, level)
        if token.text == "sorry":
            return self.node("hole", token.start)
        if token.text in ("(", "<"):
            close = ")" if token.text == "(" else ">"
            items, _ = self.series(close, lambda: self.expr(typed=True))
            if token.text == "<":
                if not items:
                    raise SourceError("empty implicit group", token.start, token.end)
                return self.node("group", token.start, items)
            return self.node("tuple", token.start, items)
        if token.text == ".":
            return self.node("ctor", token.start, self.name())
        if token.text == "{":
            return self.brace(token)
        if token.text == "match":
            self.newlines()
            subject = self.expr(stop_brace=True)
            motive = self.motive()
            self.newlines()
            self.need("{")
            arms, _ = self.series("}", self.arm)
            auxiliaries = []
            while self.accept_after_lines("and"):
                self.newlines()
                family = self.expr(False)
                other_motive = self.motive()
                if other_motive is None:
                    self.fail("expected an auxiliary motive")
                self.newlines()
                self.need("{")
                other_arms, _ = self.series("}", self.arm)
                auxiliaries.append((family, other_motive, other_arms))
            return self.node("match", token.start, subject, motive, arms, tuple(auxiliaries))
        if token.text in ("struct", "enum"):
            indices, sort = (), None
            self.newlines()
            if token.text == "enum" and self.accept("("):
                indices, _ = self.series(")", lambda: self.expr(typed=True))
                self.newlines()
                self.need(":")
                self.newlines()
                sort = self.expr(False, stop_brace=True)
            self.newlines()
            self.need("{")
            if token.text == "struct":
                fields, _ = self.series("}", self.field)
            else:
                fields, _ = self.series("}", lambda: self.constructor(bool(indices)))
            return self.node(token.text, token.start, indices, sort, fields)
        if token.text == "quotient":
            self.need("(")
            operands, _ = self.series(")", self.expr)
            if len(operands) != 2:
                raise SourceError("quotient requires a carrier and a relation", token.start, token.end)
            return self.node("quotient", token.start, *operands)
        if re.fullmatch(IDENT, token.text) and token.text not in KEYWORDS:
            return self.node("name", token.start, token)
        raise SourceError(f"unexpected token {token.text!r}", token.start, token.end)

    def brace(self, opening):
        self.newlines()
        if self.accept("}"):
            return self.node("empty", opening.start)
        bindings = []
        while not self.at("}"):
            if self.token.text in CLOSERS or not self.token.text:
                self.missing_close("}")
            item = self.expr()
            annotation = self.annotation(typed=True)
            if annotation and not self.at("=") and not bindings and item.kind == "name":
                fields, _ = self.series("}", self.field, ((item.args[0], annotation),))
                return self.node("record", opening.start, fields)
            if self.at("="):
                value = self.binding_value()
                self.statement_end("}")
                bindings.append((item, annotation, value))
                continue
            if annotation:
                self.fail("expected '=' after the local type annotation")
            self.accept(";")
            self.newlines()
            self.need("}")
            if not bindings:
                return self.node("grouped", opening.start, item)
            return self.node("block", opening.start, tuple(bindings), item)
        self.fail("expected a block result")

    def field(self):
        name = self.name()
        self.need(":")
        self.newlines()
        return name, self.expr(typed=True)

    def constructor(self, indexed):
        name = self.name()
        payload = result = None
        if indexed:
            if token := self.accept("("):
                items, trailing = self.series(")", lambda: self.expr(typed=True))
                payload = items[0] if len(items) == 1 and not trailing else self.node("tuple", token.start, items)
            self.need(":")
            self.newlines()
            result = self.expr()
        elif self.accept(":"):
            self.newlines()
            payload = self.expr()
        return name, payload, result

    def motive(self):
        if not self.accept_after_lines("motive"):
            return None
        self.newlines()
        self.need("{")
        return self.brace(self.tokens[self.i - 1])

    def arm(self):
        if token := self.accept("respect"):
            self.need("(")
            patterns, _ = self.series(")", lambda: self.expr(False, typed=True))
            self.need("=>")
            self.newlines()
            return self.node("respect", token.start, patterns, self.expr())
        pattern = self.expr(False, typed=True)
        hypotheses = None
        if self.accept_after_lines("with"):
            self.need("(")
            hypotheses, _ = self.series(")", lambda: self.expr(False, typed=True))
        self.need("=>")
        self.newlines()
        return self.node("arm", pattern.start, pattern, hypotheses, self.expr())
