"""Lower the parsed language to a sealed Lean elaboration interface."""

from dataclasses import dataclass, field

from .syntax import Node, Parser, SourceError, Token


def encoded(prefix, text):
    return prefix + text.encode().hex()


def global_name(text):
    return "DTLUser." + encoded("d_", text)


def member(text):
    return encoded("m_", text)


def unparen(node):
    while node.kind == "paren":
        node = node.args[0]
    return node


def at(token, message):
    return SourceError(message, token.start, token.end)


def name_of(node):
    node = unparen(node)
    if node.kind != "name":
        raise at(node, "expected a binding name")
    return node.args[0]


def is_sort(node):
    return node is not None and unparen(node).kind == "sort"


@dataclass
class Symbol:
    token: Token
    backend: str
    kind: str


@dataclass
class Compilation:
    source: str
    errors: list = field(default_factory=list)
    symbols: list = field(default_factory=list)
    references: list = field(default_factory=list)
    scopes: list = field(default_factory=list)
    lines: list = field(default_factory=list)
    origins: list = field(default_factory=list)

    def emit(self, text, node=None):
        for line in text.splitlines():
            self.lines.append(line)
            self.origins.append(node)

    def lean(self):
        return "\n".join(self.lines) + "\n"


class Compiler:
    def __init__(self, source, editor=False):
        self.result = Compilation(source)
        self.globals = {}
        self.levels = {}
        self.axioms = []
        self.serial = 0
        self.editor = editor

    def fresh(self, name="arg", last=False):
        self.serial += 1
        return f"{'last' if last else 'v'}_{self.serial}_{name.encode().hex()}"

    def bind(self, token, scope, last=False):
        backend = self.fresh(token.text, last)
        if token.text != "_":
            symbol = Symbol(token, backend, "local")
            scope[token.text] = symbol
            self.result.symbols.append(symbol)
        return backend

    def reference(self, token, scope):
        symbol = scope.get(token.text) or self.globals.get(token.text)
        if not symbol:
            raise at(token, f"unknown name {token.text!r}")
        self.result.references.append((token, symbol))
        return symbol.backend

    def level(self, node):
        if node.kind == "number":
            return node.args[0]
        if node.kind == "levelname":
            token = node.args[0]
            if token.text not in self.levels:
                raise at(token, f"unknown universe level {token.text!r}")
            return self.levels[token.text]
        op, args = node.args
        levels = [self.level(x) for x in args]
        if op == "succ":
            return f"({levels[0]} + 1)"
        return f"({op} {levels[0]} {levels[1]})"

    def checked(self, node, scope, type_mode=False):
        expr = self.expr(node, scope, type_mode)
        check = f"(@dtCheck[/-DTL:{node.start}:{node.end}-/{expr}/-DTL:end-/])"
        if self.editor:
            return f"(@dtObserve[{node.start}; {node.end}; {check}])"
        return check

    def expr(self, node, scope, type_mode=False):
        if self.editor:
            self.result.scopes.append((node.start, node.end, tuple(scope.values())))
        node = unparen(node)
        args = node.args
        match node.kind:
            case "name":
                return self.reference(args[0], scope)
            case "sort":
                name, level = args
                return f"({name} {self.level(level)})" if level else name
            case "hole":
                raise at(node, "unfinished proof: sorry")
            case "arrow":
                return self.arrow(node, scope, type_mode)
            case "tuple":
                if type_mode:
                    return self.product(args[0], scope)
                if not args[0]:
                    return "dtUnit"
                if any(unparen(x).kind == "typed" for x in args[0]):
                    return self.product(args[0], scope)
                value = f"dtTuple[{', '.join(self.checked(x, scope) for x in args[0])}]"
                type_form = self.try_form(lambda: self.product(args[0], scope))
                return f"dtChoice[{type_form}; {value}]" if type_form else value
            case "sum":
                return f"dtSum[{self.expr(args[0], scope, True)}; {self.expr(args[1], scope, True)}]"
            case "as":
                return f"({self.checked(args[0], scope, is_sort(args[1]))} : {self.expr(args[1], scope, True)})"
            case "call":
                fn, arg = args
                if unparen(fn).kind == "ctor":
                    tag = unparen(fn).args[0]
                    return self.constructor_value(tag, arg, scope)
                return f"dtCall[{self.expr(fn, scope)}; {self.checked(arg, scope)}]"
            case "implicit":
                fn, values = args
                operands = ", ".join(self.checked(x, scope) for x in values)
                return f"dtImplicit[{self.expr(fn, scope)}; {operands}]"
            case "levels":
                fn, levels = args
                ref = self.expr(fn, scope)
                if not ref.startswith("DTLUser.") or " " in ref:
                    raise at(node, "universe arguments require a declaration name")
                return f"dtLevels[{ref}; {', '.join(self.level(x) for x in levels)}]"
            case "ctor":
                return self.constructor_value(args[0], None, scope)
            case "proj":
                target, token = args
                if unparen(target).kind == "name":
                    root = unparen(target).args[0]
                    combined = f"{root.text}.{token.text}"
                    if root.text not in scope and combined in self.globals:
                        return self.reference(Token(combined, root.start, token.end), scope)
                return f"dtProjection[{self.expr(target, scope)}; {member(token.text)}; {token.start}; {token.end}]"
            case "record":
                return self.record(node, scope)
            case "empty":
                return f"dtEmpty[{node.start}; {node.end}]"
            case "block":
                return self.block(args, scope)
            case "match":
                return self.match_expr(node, scope)
            case "quotient":
                return f"dtQuotient[{self.expr(args[0], scope, True)}; {self.expr(args[1], scope)}]"
            case _:
                raise at(node, f"{node.kind} is not a term in this position")

    def try_form(self, build):
        counts = [(self.result.references, len(self.result.references)),
                  (self.result.symbols, len(self.result.symbols)),
                  (self.result.scopes, len(self.result.scopes))]
        try:
            return build()
        except SourceError:
            for collection, count in counts:
                del collection[count:]
            return None

    def parts(self, pattern):
        pattern = unparen(pattern)
        return pattern.args if pattern.kind == "typed" else (pattern, None)

    def product(self, values, scope):
        scope = scope.copy()
        binders = []
        for value in values:
            head, ty = self.parts(value)
            if ty is None:
                name = self.fresh()
                type_expr = self.expr(head, scope, True)
            else:
                type_expr = self.expr(ty, scope, True)
                name = self.bind(name_of(head), scope)
            binders.append(f"({name} : {type_expr})")
        return f"dtProduct[{', '.join(binders)}]"

    def tuple_pattern_type(self, pattern, inner_scope):
        values = unparen(pattern).args[0]
        if all(unparen(v).kind == "typed" for v in values):
            return self.product(values, inner_scope)
        return None

    def arrow(self, node, scope, type_mode):
        input_node, result, body = node.args
        pattern, ty = self.parts(input_node)
        pattern = unparen(pattern)
        original_scope = scope
        scope = scope.copy()
        if result is not None and type_mode:
            raise at(result, "a dependent function type cannot have a lambda result annotation")
        if not type_mode and ty is None and result is None and pattern.kind not in ("name", "group", "tuple", "record"):
            return self.arrow(node, scope, True)
        if pattern.kind == "group":
            binders = []
            values = pattern.args[0]
            for i, value in enumerate(values):
                head, annotation = self.parts(value)
                if type_mode and annotation is None:
                    raise at(value, "implicit parameter type is required")
                annotation = self.expr(annotation, scope, True) if annotation else None
                name = self.bind(name_of(head), scope, i == len(values) - 1)
                binders.append("{" + (f"{name} : {annotation}" if annotation else name) + "}")
            term = self.wrap_arrow(binders, [], body, result, scope, type_mode, original_scope)
            if type_mode:
                return term
            required = int(any(self.parts(value)[1] is None for value in values))
            return f"dtLambda[{len(values)}; {required}; {term}]"
        if type_mode and ty is None and pattern.kind != "tuple":
            return f"({self.expr(pattern, scope, True)} → {self.expr(body, scope, True)})"
        if ty is None and pattern.kind == "tuple":
            annotation = (self.product(pattern.args[0], scope) if type_mode
                          else self.tuple_pattern_type(pattern, scope))
        else:
            annotation = self.expr(ty, scope, True) if ty else None
        if pattern.kind == "name":
            name = self.bind(pattern.args[0], scope)
            lets = []
        else:
            name = self.fresh()
            lets = self.bind_pattern(pattern, name, scope, components_in_type=type_mode)
        binders = [f"({name} : {annotation})" if annotation else name]
        term = self.wrap_arrow(binders, lets, body, result, scope, type_mode, original_scope)
        if not type_mode and annotation is None:
            term = f"dtLambda[0; 1; {term}]"
        if not type_mode and result is None and ty is None and pattern.kind == "name":
            token = pattern.args[0]
            # A bare identifier in a universe context is a domain, if it resolves.
            # Keep the lambda alternative for ordinary value contexts.
            if token.text in self.globals or token.text in original_scope:
                type_form = self.try_form(lambda: self.arrow(node, original_scope, True))
                if type_form:
                    return f"dtChoice[{type_form}; {term}]"
        return term

    def wrap_arrow(self, binders, lets, body, result, scope, type_mode, outer):
        if type_mode:
            expr = self.expr(body, scope, True)
            op, sep = "∀", ","
        else:
            expr = self.checked(body, scope, is_sort(result))
            if result is not None:
                expr = f"({expr} : {self.expr(result, scope, True)})"
            op, sep = "fun", "=>"
        expr = self.bind_info(expr, scope, outer)
        return f"({op} {' '.join(binders)} {sep} {self.lets(lets, expr)})"

    def bind_info(self, expr, scope, outer):
        if not self.editor:
            return expr
        spans = [f"({s.backend}, {s.token.start}, {s.token.end})" for name, s in scope.items()
                 if outer.get(name) != s and s.backend.startswith(("v_", "last_"))]
        return f"(@dtBindings[{', '.join(spans)}; {expr}])" if spans else expr

    @staticmethod
    def lets(bindings, final):
        if not bindings:
            return final
        lets = " ".join(f"let {name} := {value};" for name, value in bindings)
        return f"({lets} {final})"

    def bind_pattern(self, node, value, scope, components_in_type=False):
        pattern, ty = self.parts(node)
        pattern = unparen(pattern)
        if components_in_type and ty is None and pattern.kind != "tuple":
            return []
        if ty is not None and not components_in_type:
            value = f"({value} : {self.expr(ty, scope, True)})"
        if pattern.kind == "name":
            name = self.bind(pattern.args[0], scope)
            return [(name, value)]
        if pattern.kind == "tuple":
            out = []
            values = pattern.args[0]
            if not values:
                return [(self.fresh(), f"({value} : PUnit.{{1}})")]
            for i, sub in enumerate(values):
                out.extend(self.bind_pattern(
                    sub, f"dtPart[{value}; {i}; {len(values)}]", scope, components_in_type))
            return out
        if pattern.kind == "record":
            out = []
            if not pattern.args[0]:
                raise at(pattern, "an empty record pattern is not supported")
            for token, sub in pattern.args[0]:
                out.extend(self.bind_pattern(sub, f"dtProjection[{value}; {member(token.text)}; {token.start}; {token.end}]", scope))
            return out
        raise at(pattern, "lambda and definition inputs must be irrefutable patterns")

    def block(self, args, scope):
        bindings, body = args
        scope = scope.copy()
        lets = []
        for pat, ty, value in bindings:
            if ty is None:
                pat, ty = self.parts(pat)
            checked = self.checked(value, scope, is_sort(ty))
            if ty:
                checked = f"({checked} : {self.expr(ty, scope, True)})"
            if unparen(pat).kind == "name":
                lets.extend(self.bind_pattern(pat, checked, scope))
            else:
                temp = self.fresh()
                lets.append((temp, checked))
                lets.extend(self.bind_pattern(pat, temp, scope))
        return self.lets(lets, self.bind_info(self.checked(body, scope), scope, {}))

    def record(self, node, scope):
        seen = set()
        parts = []
        for token, value in node.args[0]:
            if token.text in seen:
                raise at(token, f"duplicate field {token.text!r}")
            seen.add(token.text)
            parts.append(f"{member(token.text)} {token.start} {token.end} := {self.checked(value, scope)}")
        return f"dtRecord[{node.start}; {node.end}; {', '.join(parts)}]"

    def constructor_value(self, tag, arg, scope):
        args = [] if arg is None else self.payload(arg)
        text = ", ".join(self.checked(x, scope) for x in args)
        return f"dtCtor[{member(tag.text)}; {tag.start}; {tag.end}; {text}]"

    @staticmethod
    def payload(arg):
        arg = unparen(arg)
        return arg.args[0] if arg.kind == "tuple" else (arg,)

    def pattern(self, node, scope):
        node = unparen(node)
        args = node.args
        if node.kind == "name":
            token = args[0]
            return "_" if token.text == "_" else self.bind(token, scope)
        if node.kind == "ctor":
            token = args[0]
            return f"dtCtorPattern[{member(token.text)}; {token.start}; {token.end};]"
        if node.kind == "call" and unparen(args[0]).kind == "ctor":
            token = unparen(args[0]).args[0]
            parts = ", ".join(self.pattern(x, scope) for x in self.payload(args[1]))
            return f"dtCtorPattern[{member(token.text)}; {token.start}; {token.end}; {parts}]"
        if node.kind == "record":
            fields = ", ".join(f"{member(k.text)} {k.start} {k.end} := {self.pattern(v, scope)}"
                               for k, v in args[0])
            return f"dtRecordPattern[{fields}]"
        if node.kind == "typed":
            pattern = self.pattern(args[0], scope)
            return f"dtTypedPattern[{pattern}; {self.expr(args[1], scope, True)}]"
        if node.kind == "tuple":
            return "dtTuplePattern[" + ", ".join(self.pattern(x, scope) for x in args[0]) + "]"
        raise at(node, "invalid match pattern")

    def match_expr(self, node, scope):
        subject, motive, arms, auxiliaries = node.args
        value = self.expr(subject, scope)
        motive_text = f" motive ({self.expr(motive, scope)})" if motive else ""
        out = self.arms(arms, scope)
        for family, other_motive, other_arms in auxiliaries:
            out += (f" and {self.expr(family, scope, True)} motive "
                    f"({self.expr(other_motive, scope)}) {{ {self.arms(other_arms, scope)} }}")
        return f"dtMatch[ {value}{motive_text} {out} ]"

    def arms(self, arms, scope):
        out = []
        for arm in arms:
            if arm.kind == "respect":
                patterns, body = arm.args
                local = scope.copy()
                binders = [self.bind(name_of(p), local) for p in patterns]
                value = self.bind_info(self.checked(body, local), local, scope)
                out.append(f"respect ({', '.join(binders)}) => {value}")
            else:
                pattern, hypotheses, body = arm.args
                local = scope.copy()
                pat = self.pattern(pattern, local)
                with_clause = ""
                if hypotheses is not None:
                    hs = ", ".join(self.pattern(h, local) for h in hypotheses)
                    with_clause = f" with ({hs})"
                value = self.bind_info(self.checked(body, local), local, scope)
                out.append(f"| {pat}{with_clause} => {value}")
        return " ".join(out)

    def family_shape(self, decl):
        _, sort, value = decl.args
        groups = []
        value = unparen(value)
        while value.kind == "arrow":
            pattern, annotation, body = value.args
            groups.append(unparen(pattern))
            if annotation is not None:
                sort = annotation
            value = unparen(body)
        if value.kind not in ("struct", "enum"):
            return None
        indices, index_sort, fields = value.args
        sort = index_sort or sort
        if not is_sort(sort):
            raise at(value, "nominal definitions require a result universe")
        return groups, indices, sort, fields, value.kind

    def parameters(self, groups, scope):
        out = []
        for group in groups:
            group = unparen(group)
            if group.kind == "tuple":
                parts = group.args[0]
                ty = self.product(parts, scope)
                name = self.fresh()
                out.append((name, f"({name} : {ty})"))
                for i, part in enumerate(parts):
                    pattern, annotation = self.parts(part)
                    if annotation is None:
                        raise at(part, "tuple parameters and indices need named types")
                    token = name_of(pattern)
                    projection = f"dtPart[{name}; {i}; {len(parts)}]"
                    self.bind(token, scope)
                    if token.text != "_":
                        scope[token.text].backend = projection
                continue
            implicit = group.kind == "group"
            values = group.args[0] if implicit else (group,)
            for i, pattern in enumerate(values):
                pat, ty = self.parts(pattern)
                if ty is None:
                    raise at(pattern, "nominal parameters and indices need types")
                type_expr = self.expr(ty, scope, True)
                name = self.bind(name_of(pat), scope, implicit and i == len(values) - 1)
                braces = ("{", "}") if implicit else ("(", ")")
                out.append((name, f"{braces[0]}{name} : {type_expr}{braces[1]}"))
        return out

    def family(self, decl, shape):
        name = decl.args[0]
        groups, indices, sort, fields, kind = shape
        scope = {}
        params = self.parameters(groups, scope)
        index_scope = scope.copy()
        index_groups = indices if len(indices) <= 1 else (
            Node("tuple", indices[0].start, indices[-1].end, (indices,)),
        )
        indexes = self.parameters(index_groups, index_scope)
        header = " ".join(bind for _, bind in params)
        sort_expr = self.expr(sort, {}, True)
        target = f"(@{global_name(name.text)} {' '.join(n for n, _ in params)})"
        if not params:
            target = global_name(name.text)
        if indexes:
            sort_expr = f"{indexes[0][1]} → {sort_expr}"
        proof_record = kind == "struct" and sort_expr in ("Prop", "(Sort 0)")
        command = "structure" if kind == "struct" and not proof_record else "inductive"
        lines = [f"{command} {global_name(name.text)} {header} : {sort_expr} where"]
        seen = set()
        proof_fields = []
        for field in fields:
            token = field[0]
            if token.text in seen:
                raise at(token, f"duplicate member {token.text!r}")
            seen.add(token.text)
            if kind == "struct":
                ty = self.expr(field[1], scope, True)
                backend_field = member(token.text)
                if proof_record:
                    proof_fields.append(f"({backend_field} : {ty})")
                else:
                    lines.append(f"  {backend_field} : {ty}")
                scope[token.text] = Symbol(token, backend_field, "field")
            else:
                _, payload, result = field
                local = scope.copy()
                binders = []
                for part in self.payload(payload) if payload is not None else ():
                    pat, ty = self.parts(part)
                    if ty is None:
                        type_expr = self.expr(pat, local, True)
                        local_name = self.fresh()
                    else:
                        type_expr = self.expr(ty, local, True)
                        local_name = self.bind(name_of(pat), local)
                    binders.append(f"({local_name} : {type_expr})")
                return_type = self.expr(result, local, True) if result else target
                lines.append(f"  | {member(token.text)} {' '.join(binders)} : {return_type}")
            self.result.symbols.append(Symbol(token, f"{global_name(name.text)}.{member(token.text)}",
                                              "field" if kind == "struct" else "constructor"))
        if proof_record:
            lines.append(f"  | mk {' '.join(proof_fields)} : {target}")
            keys = " ".join(member(token.text) for token, _ in fields)
            lines.append(f"dtRegisterRecord {global_name(name.text)} dtFields {keys}")
        return "\n".join(lines)

    def register(self, decl, kind="declaration"):
        name = decl.args[0]
        if name.text in self.globals:
            raise at(name, f"duplicate declaration {name.text!r}")
        if "." in name.text:
            root = self.globals.get(name.text.split(".")[0])
            if not root or root.kind != "family":
                raise at(name, "a dotted declaration must have an earlier nominal prefix")
        symbol = Symbol(name, global_name(name.text), kind)
        self.globals[name.text] = symbol
        self.result.symbols.append(symbol)
        return symbol

    def declaration(self, decl):
        token, annotation, value = decl.args
        shape = self.family_shape(decl)
        if shape:
            symbol = self.register(decl, "family")
            if shape[4] == "struct":
                del self.globals[token.text]
                command = self.family(decl, shape)
                self.globals[token.text] = symbol
            else:
                command = self.family(decl, shape)
        elif value.kind == "axiom":
            if not annotation:
                raise at(value, "axiom requires a complete explicit type")
            ty = self.expr(annotation, {}, True)
            symbol = self.register(decl, "axiom")
            command = f"axiom {symbol.backend} : {ty}"
            self.axioms.append(symbol.backend)
        elif value.kind == "hole":
            if annotation:
                ty = self.expr(annotation, {}, True)
                # Verify the statement independently without making the hole available.
                command = f"#check {ty}"
                self.result.emit(command, decl)
            raise at(value, "unfinished proof: sorry")
        else:
            ty = f" : {self.expr(annotation, {}, True)}" if annotation else ""
            val = self.checked(value, {}, is_sort(annotation))
            symbol = self.register(decl)
            command = f"noncomputable def {symbol.backend}{ty} := {val}"
        self.result.emit(command, decl)
        self.audit(symbol, decl)

    def audit(self, symbol, decl):
        allow = f" allow {' '.join(self.axioms)}" if self.axioms else ""
        self.result.emit(f"dtAudit {symbol.backend}{allow}", decl)

    def mutual(self, node):
        declarations = node.args[0]
        shapes = [self.family_shape(decl) for decl in declarations]
        if any(shape is None or shape[4] != "enum" for shape in shapes):
            raise at(node, "mutual groups must contain inductive enum declarations")
        symbols = [self.register(decl, "family") for decl in declarations]
        commands = [self.family(decl, shape) for decl, shape in zip(declarations, shapes)]
        self.result.emit("mutual", node)
        for command, decl in zip(commands, declarations):
            self.result.emit(command, decl)
        self.result.emit("end", node)
        for symbol, decl in zip(symbols, declarations):
            self.audit(symbol, decl)

    def compile(self):
        declarations, errors = Parser(self.result.source).file()
        self.result.errors.extend(errors)
        self.result.emit("import DTL\nset_option autoImplicit false\nset_option linter.unusedVariables false")
        if self.editor:
            self.result.emit("set_option dtl.editor true")
        for node in declarations:
            saved = self.globals.copy()
            symbol_count = len(self.result.symbols)
            ref_count = len(self.result.references)
            try:
                if node.kind == "mutual":
                    self.mutual(node)
                elif node.kind == "universe":
                    names = []
                    for token in node.args[0]:
                        if token.text in self.levels:
                            raise at(token, f"duplicate universe {token.text!r}")
                        backend = encoded("u_", token.text)
                        self.levels[token.text] = backend
                        names.append(backend)
                    self.result.emit("universe " + " ".join(names), node)
                else:
                    self.declaration(node)
            except SourceError as error:
                self.globals = saved
                del self.result.symbols[symbol_count:]
                del self.result.references[ref_count:]
                self.result.errors.append(error)
        return self.result
