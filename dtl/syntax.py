"""Tokens and a source-spanned recursive-descent parser for DTL."""

from dataclasses import dataclass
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


class SourceError(Exception):
    def __init__(self, message, start, end=None):
        super().__init__(message)
        self.start = start
        self.end = start + 1 if end is None else end


IDENT = r"(?:[^\W\d]|_)(?:\w)*"
KEYWORDS = frozenset("""
    Prop Type Sort universe enum struct mutual match motive with and respect
    quotient axiom let as sorry
""".split())
TOKEN = re.compile(rf"//[^\n]*|\s+|=>|{IDENT}|[0-9]+|[(){{}}<>.,:;=|@]|.", re.UNICODE)


def lex(source):
    return [
        Token(m[0], m.start(), m.end()) for m in TOKEN.finditer(source)
        if not m[0].isspace() and not m[0].startswith("//")
    ] + [Token("", len(source), len(source))]


class Parser:
    def __init__(self, source):
        self.tokens = lex(source)
        self.i = 0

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
            self.fail(f"expected {text!r}")
        return self.take()

    def fail(self, message):
        raise SourceError(message, self.token.start, self.token.end)

    def name(self, wildcard=False):
        if (not re.fullmatch(IDENT, self.token.text) or self.token.text in KEYWORDS
                or (self.at("_") and not wildcard)):
            self.fail("expected an identifier")
        return self.take()

    def node(self, kind, start, *args):
        return Node(kind, start, self.tokens[self.i - 1].end, args)

    def series(self, closing, item):
        values = []
        trailing = False
        while not self.at(closing):
            values.append(item())
            trailing = bool(self.accept(","))
            if not trailing:
                break
        self.need(closing)
        return tuple(values), trailing

    def file(self):
        items, errors = [], []
        while self.token.text:
            origin = self.i
            try:
                if token := self.accept("universe"):
                    names, _ = self.series(";", self.name)
                    if not names:
                        raise SourceError("expected a universe name", token.start)
                    items.append(self.node("universe", token.start, names))
                elif token := self.accept("mutual"):
                    self.need("{")
                    declarations = []
                    while not self.at("}"):
                        declarations.append(self.declaration())
                    self.need("}")
                    if not declarations:
                        raise SourceError("empty mutual declaration", token.start)
                    items.append(self.node("mutual", token.start, tuple(declarations)))
                else:
                    items.append(self.declaration())
            except SourceError as error:
                errors.append(error)
                if self.i == origin:
                    self.take()
                while self.token.text and not self.accept(";"):
                    self.take()
        return items, errors

    def declaration(self):
        name = self.name()
        if self.accept("."):
            part = self.name()
            name = Token(f"{name.text}.{part.text}", name.start, part.end)
        annotation = self.expr() if self.accept(":") else None
        self.need("=")
        if token := self.accept("axiom"):
            value = self.node("axiom", token.start)
        else:
            value = self.expr()
        self.need(";")
        return self.node("decl", name.start, name, annotation, value)

    def expr(self, arrow=True, typed=False, result=True, union=True):
        head = self.postfix()
        if self.accept("as"):
            head = self.node("as", head.start, head, self.expr(False, union=False))
        while union and self.accept("|"):
            right = self.expr(False, union=False)
            head = self.node("sum", head.start, head, right)
        annotation = None
        if typed and self.accept(":"):
            return self.node("typed", head.start, head, self.expr(arrow))
        if self.at(":") and arrow and result:
            old = self.i
            self.take()
            annotation = self.expr(False)
            if not (arrow and self.at("=>")):
                self.i = old
                annotation = None
        if arrow and self.accept("=>"):
            return self.node("arrow", head.start, head, annotation, self.expr())
        return head

    def postfix(self):
        head = self.primary()
        while True:
            if token := self.accept("("):
                args, trailing = self.series(")", lambda: self.expr(typed=True))
                if len(args) == 1 and not trailing:
                    value = args[0]
                else:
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
                level = self.level()
                self.need(">")
            if token.text == "Sort" and level is None:
                self.fail("Sort requires a universe level")
            return self.node("sort", token.start, token.text, level)
        if token.text == "sorry":
            return self.node("hole", token.start)
        if token.text in ("(", "<"):
            close = ")" if token.text == "(" else ">"
            items, trailing = self.series(close, lambda: self.expr(typed=True))
            if token.text == "<":
                if not items:
                    raise SourceError("empty implicit group", token.start, token.end)
                return self.node("group", token.start, items)
            if len(items) == 1 and not trailing:
                return self.node("paren", token.start, items[0])
            return self.node("tuple", token.start, items)
        if token.text == ".":
            return self.node("ctor", token.start, self.name())
        if token.text == "{":
            if self.accept("}"):
                return self.node("empty", token.start)
            if self.tokens[self.i + 1].text == ":" and not self.at("let"):
                fields, _ = self.series("}", self.field)
                return self.node("record", token.start, fields)
            bindings = []
            while self.accept("let"):
                pattern = self.expr(False, typed=True)
                self.need("=")
                value = self.expr()
                self.need(";")
                bindings.append((pattern, value))
            value = None if self.at("}") else self.expr()
            self.need("}")
            return self.node("block", token.start, tuple(bindings), value)
        if token.text == "match":
            subject = self.expr()
            motive = self.motive()
            self.need("{")
            arms, _ = self.series("}", self.arm)
            auxiliaries = []
            while self.accept("and"):
                family = self.expr(False)
                other_motive = self.motive()
                if other_motive is None:
                    self.fail("expected an auxiliary motive")
                self.need("{")
                other_arms, _ = self.series("}", self.arm)
                auxiliaries.append((family, other_motive, other_arms))
            return self.node("match", token.start, subject, motive, arms, tuple(auxiliaries))
        if token.text in ("struct", "enum"):
            indices, sort = (), None
            if token.text == "enum" and self.accept("("):
                indices, _ = self.series(")", lambda: self.expr(typed=True))
                self.need(":")
                sort = self.expr(False)
            self.need("{")
            if token.text == "struct":
                fields, _ = self.series("}", self.field)
            else:
                fields, _ = self.series("}", lambda: self.constructor(bool(indices)))
            return self.node(token.text, token.start, indices, sort, fields)
        if token.text == "quotient":
            self.need("(")
            carrier = self.expr()
            self.need(",")
            relation = self.expr()
            self.accept(",")
            self.need(")")
            return self.node("quotient", token.start, carrier, relation)
        if re.fullmatch(IDENT, token.text) and token.text not in KEYWORDS:
            return self.node("name", token.start, token)
        raise SourceError(f"unexpected token {token.text!r}", token.start, token.end)

    def field(self):
        name = self.name()
        self.need(":")
        return name, self.expr()

    def constructor(self, indexed):
        name = self.name()
        payload = result = None
        if indexed:
            if token := self.accept("("):
                items, trailing = self.series(")", lambda: self.expr(typed=True))
                payload = items[0] if len(items) == 1 and not trailing else self.node("tuple", token.start, items)
            self.need(":")
            result = self.expr()
        elif self.accept(":"):
            payload = self.expr()
        return name, payload, result

    def motive(self):
        if not self.accept("motive"):
            return None
        self.need("(")
        result = self.expr()
        self.need(")")
        return result

    def arm(self):
        if token := self.accept("respect"):
            self.need("(")
            patterns, _ = self.series(")", lambda: self.expr(False, typed=True))
            self.need("=>")
            return self.node("respect", token.start, patterns, self.expr())
        pattern = self.expr(False, typed=True)
        hypotheses = None
        if self.accept("with"):
            self.need("(")
            hypotheses, _ = self.series(")", lambda: self.expr(False, typed=True))
        self.need("=>")
        return self.node("arm", pattern.start, pattern, hypotheses, self.expr())
