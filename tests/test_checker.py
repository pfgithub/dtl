import pathlib
import unittest

from dtl.checker import Checker, source_names
from dtl.syntax import Parser

from exercise_proofs import PROOFS


ROOT = pathlib.Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "tests" / "fixtures"
BOOL = "Flag: Type = enum { on, off };\n"
TRUE = "True: Prop = enum { intro };\ntrue: True = .intro;\n"
FAMILIES = """
Flag: Type = enum { on, off };
Exists = <A: Type,P: (A) Prop> Prop :: enum { intro: (a: A, P(a)) };
Eq = <A: Type,a: A> enum (b: A): Prop { refl: Eq<A,a>(a) };
"""


class CheckerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker = Checker()
        cls.checker.prepare()

    def good(self, source):
        result = self.checker.check(source)
        self.assertFalse(result.diagnostics, "\n".join(d.message for d in result.diagnostics))
        return {source_names(name): data for name, data in result.checked.items()}

    def bad(self, source, reason):
        report = self.checker.check(source)
        text = "\n".join(issue.message for issue in report.diagnostics)
        self.assertRegex(text, reason)
        self.assertNotIn("bad", [source_names(name) for name in report.checked])

    def test_positive_fixtures(self):
        for path in sorted(FIXTURES.glob("*.dt")):
            with self.subTest(fixture=path.name):
                data = self.good(path.read_text())
                expected = {
                    "logic.dt": {"excluded_middle": ["excluded_middle"],
                                 "de_morgan_and": ["excluded_middle"]},
                    "quotients.dt": {"quotient_sound": ["quotient_sound"], "related": ["quotient_sound"]},
                }.get(path.name, {})
                observed = {name: list(map(source_names, note["axioms"]))
                            for name, note in data.items() if note["axioms"]}
                self.assertEqual(observed, expected)

    def test_original_exercises_and_holes(self):
        source = (ROOT / "usercode.dt").read_text()
        declarations, errors = Parser(source).file()
        self.assertFalse(errors)
        names = [node.args[0].text for node in declarations]
        self.assertEqual(len(names), 73)
        self.assertTrue({"Or.elim", "False.elim", "False.summon"}.issubset(names))
        checked = self.good(source)
        self.assertEqual(set(checked), set(names))
        holes = {n.args[0].text for n in declarations if n.args[2].kind == "hole"}
        self.assertEqual(holes, PROOFS.keys())
        self.assertTrue(all("sorry" in checked[name]["axioms"] for name in holes))
        for decl in reversed(declarations):
            name, _, value = decl.args
            if value.kind == "hole":
                source = source[:value.start] + PROOFS[name.text] + source[value.end:]
        checked = self.good(source)
        self.assertEqual(set(checked), set(names))
        constructive = {name for name, item in checked.items() if not item["axioms"]}
        self.assertIn("not_exists", constructive)
        self.assertIn("eq_subst", constructive)
        self.assertEqual(list(map(source_names, checked["not_forall"]["axioms"])), ["summon"])
        self.assertEqual(list(map(source_names, checked["double_negation_elim"]["axioms"])), ["summon"])

    def test_sorry_checks_each_position_and_tracks_dependencies(self):
        source = FAMILIES + """
        Other: Type = enum { tag }
        pair = <P: Prop> (other: Other) (Flag, P) :: {
            flag: Flag = sorry
            (flag, sorry)
        }
        reuse = <P: Prop> pair<P>(.tag)
        by_case = (flag: Flag) Flag :: match flag {
            .on => sorry
            .off => sorry
        }
        infer_case = (flag: Flag) match flag {
            .on => sorry
            .off => flag
        }
        id = <A: Type> (x: A) x
        inferred: Flag = id(sorry)
        """
        data = self.good(source)
        for name in ("pair", "reuse", "by_case", "infer_case", "inferred"):
            self.assertEqual(data[name]["axioms"], ["sorry"])
        self.assertEqual(data["id"]["axioms"], [])
        self.bad(source + "bad: (Flag, Flag) = (sorry, {Other :: .tag});", "type mismatch")
        self.bad(source + "bad: Flag = { unused: Flag = sorry; missing };", "unknown name")
        self.bad(source + "bad: Flag = match {Flag :: .on} { .on => sorry };", "missing")
        self.bad(source + "bad: Eq<Flag,sorry>(sorry) = .refl;", "constructor has type")
        self.bad(source + "bad = sorry;", "failed to infer definition type")

    def test_newline_definitions_and_block_results(self):
        data = self.good(BOOL + """
        Empty: Type = struct ()
        empty: Empty = ()
        unit_value: () = { () }
        typed_pattern = {
            flag: Flag = .on
            flag
        }
        flip = (flag: Flag) Flag :: match flag {
            .on => { .off }
            .off => .on
        }
        run = (flag: Flag) Flag :: {
            (first, second) = (flag, flag)
            first: Flag = flip(second)
            first
        }
        value = run(.on)
        """)
        self.assertEqual(data["value"]["type"], "Flag")
        self.bad("bad = {}", "an empty block has no result")

    def test_shared_function_and_tuple_syntax(self):
        data = self.good(BOOL + """
        Endo: Type = (Flag) Flag
        identity: Endo = (x) x
        singleton: (Flag) = (.on)
        via_group = {identity}(.off)
        via_literal = {(x: Flag) Flag :: x}(.on)
        tuple_body: (Flag) (Flag) = (x)(x)
        tuple_result = tuple_body(.on)
        value = match {singleton} { (x) => x }
        first = ((x: Flag, y: Flag)) x
        nested = first((.on, .off))
        with_motive = match via_group motive {(_) Flag} { .on => .off, .off => .on }
        constant = () Flag :: .on
        unit_call = constant()
        Poly = <A: Type> (x: A) x
        implicit_call = Poly<Flag>(.on)
        Exists = <A: Type> (P: (A) Prop) Prop :: enum {
          intro: (witness: A, proof: P(witness))
        }
        """)
        self.assertEqual(data["identity"]["type"], "Endo")
        self.assertEqual(data["tuple_result"]["type"], "(Flag)")
        for name in ("via_group", "via_literal", "value", "nested", "with_motive", "unit_call", "implicit_call"):
            self.assertEqual(data[name]["type"], "Flag")

    def test_ordered_tuple_labels_and_structs(self):
        declarations = FAMILIES + TRUE + """
        Pair: Type = (left: Flag, right: Flag)
        pair: Pair = (.on, right: .off)
        from_projections = (pair.left, pair.right)
        positional: (Flag, Flag) = pair
        ascribed = {Pair :: positional}.right
        nested: ((Flag, Flag)) = (positional)
        inner = {
            (p) = ((left: Flag, right: Flag)) :: nested
            p.right
        }
        on: Flag = .on
        inferred = (left: on, on)
        direct = (left: on, on).left
        singleton_type = (field: Flag)
        type_value: (field: Type) = (field: Flag)
        get: (left: Flag, Flag) Flag = (value, _) value
        same: Eq<Flag, .on>(get(left: .on, .off)) = .refl
        relabeled = {(before: Flag, after: Flag) Flag} :: get
        relabeled_result = relabeled(before: .on, .off)

        Witness: Type = (item: Flag, proof: Eq<Flag, .on>(item))
        witness: Witness = (.on, proof: .refl)
        dependent: Eq<Flag, .on>(witness.item) = witness.proof
        Box: Type = struct (item: Flag, proof: Eq<Flag, .on>(item))
        box: Box = (item: .on, .refl)
        unpack = (b: Box) Flag :: match b { (x, _) => x }
        same_box: Eq<Flag, .on>(unpack(box)) = .refl
        Empty: Type = struct ()
        empty: Empty = ()
        from_empty = (b: Empty) Flag :: match b { () => .on }
        Choice: Type = enum { both: (left: Flag, right: Flag) }
        choice: Choice = .both(.on, right: .off)
        Children = <A: Type> Type :: enum { none, child: A }
        Tree: Type = struct (children: Children<Tree>)
        leaf: Tree = (.none)
        contents = leaf.children
        Chain: Type = struct (next: Chain)
        copy_chain = (c: Chain) Chain :: match c {
            (child) with (copied) => (copied)
        }
        Certificate: Prop = struct (witness: Flag, certify: (Flag) True)
        lambda_cert = ((w, cert): Certificate) True :: cert(w)
        local_cert = (c: Certificate) True :: {
            (w, cert) = c
            cert(w)
        }
        """
        data = self.good(declarations)
        self.assertEqual(data["inferred"]["type"], "(left: Flag, Flag)")
        self.assertEqual(data["from_projections"]["type"], "(Flag, Flag)")
        self.assertEqual(data["singleton_type"]["type"], "Type")
        self.assertEqual(data["contents"]["type"], "Children<Tree>")
        for name in ("ascribed", "direct", "inner", "relabeled_result"):
            self.assertEqual(data[name]["type"], "Flag")
        for name in ("same", "dependent", "same_box", "copy_chain", "lambda_cert", "local_cert"):
            self.assertEqual(data[name]["axioms"], [])

        for value, reason in (
            ("Pair :: (right: .off, .on)", "slot 1 expects label left"),
            ("get(.on, right: .off)", "slot 2 has no label"),
            ("(left: on, left: on)", "duplicate tuple label"),
            ("positional.left", "no such field"),
            ("{(Flag, Flag) :: pair}.left", "no such field"),
            ("Box :: witness", "type mismatch"),
            ("(c: Certificate) Flag :: c.witness", "elimination"),
            ("((w, _): Certificate) Flag :: w", "elimination"),
        ):
            with self.subTest(value=value):
                self.bad(declarations + f"bad = {value}\n", reason)

    def test_name_isolation_and_surface_rejections(self):
        for name in ("True", "False", "Nat", "Eq", "Classical", "PSigma", "sorryAx"):
            with self.subTest(name=name):
                self.bad(f"bad = {name};", "unknown name")
        for source in (
            "import Init;", "namespace N;", "bad = 3;", "bad<A: Type> = A;",
            "bad = axiom;", "bad: Prop = bad;",
        ):
            with self.subTest(source=source):
                self.bad(source, "expected|unknown name|unexpected|requires")

    def test_application_and_universes(self):
        cases = [
            (TRUE + "swap = (p: True,q: True) (q,p); bad = swap(true);", "expected|mismatch"),
            (BOOL + "bad: ((Flag,Flag),Flag) = (.on,.on,.on);", "arity"),
            (TRUE + "bad = (x) {{True :: x}};", "expected function"),
            (BOOL + "f = <A: Type,B: Type> (x: A) x; bad = f<Flag>;", "entire implicit group"),
            (BOOL + "f = <A: Type,B: Type> (x: A) x; bad = f(.on);", "expected type|metavariable|resolve"),
            ("universe u,v; f = <A: Sort<u>,B: Sort<v>> (x: A) x; bad = f@<0>;",
             "all.*universe"),
            ("bad: Type = Type;", "type mismatch"),
            ("bad: Sort<q> = Prop;", "unknown universe"),
        ]
        for source, message in cases:
            with self.subTest(source=source):
                self.bad(source, message)

    def test_construction_and_soundness(self):
        cases = [
            (FAMILIES + "bad = .on;", "expected type"),
            (BOOL + "bad: Flag = .unknown;", "unknown constructor"),
            (BOOL + "Pair: Type = struct (a: Flag, b: Flag); bad: Pair = (a: .on);", "tuple arity mismatch"),
            (FAMILIES + "bad = <A: Type,P: (A) Prop> (a: A,b: A,h: P(a)) Exists<A,P> :: .intro(b,h);",
             "type mismatch"),
            (FAMILIES + "bad = <A: Type,P: (A) Prop> (e: Exists<A,P>) A :: match e { .intro(a,_) => a };",
             "elimination|eliminate"),
            (TRUE + BOOL + "S: Prop = struct (x: Flag, h: True); bad = (s: S) Flag :: s.x;",
             "elimination"),
            (BOOL + "Other: Type = enum { tag }; bad = (f: Flag) match f {.off => {Flag | Other :: .off}, .on => {Flag :: .on} };", "type mismatch|expected"),
            ("Bad: Type = enum { intro: (Bad) Bad };", "positive|recursive"),
            (BOOL + "bad = {{Flag :: .on} | Flag};", "ascription|type|ambiguous"),
            (BOOL + "bad = (x: Flag) Flag | Flag :: x;", "ambiguous sum"),
            ("bad = <P: Prop,Q: Prop,R: Prop> (x: P) {P | Q} | {P | R} :: x;", "ambiguous sum"),
            ("bad = <P: Prop,Q: Prop> (x: P | Q) P :: match x { p: P => p };",
             "missing"),
            ("bad = <P: Prop,Q: Prop,R: Prop> (x: (P,Q) | (P,R)) P :: match x { (p,q: Q) => p };",
             "missing"),
            ("bad = <P: Prop,Q: Prop,R: Prop> (x: (P,Q) | (P,R)) P :: match x { (p,q: P) => p };",
             "pattern matches no direct sum alternative"),
            (BOOL + "bad = (x: Flag) Flag :: match x { _ => .on, .on => .off };",
             "redundant|unreachable"),
            (BOOL + "bad = (.on: Flag) .on;", "irrefutable"),
            (BOOL + "bad = (v: Flag) Flag :: match v { .on with (ih) => ih, .off => .off };",
             "expected 0 induction hypotheses"),
            (FAMILIES + "bad = (h: Eq<Flag,.on>(.off)) Eq<Flag,.on>(.off) :: .refl;",
             "constructor has type"),
        ]
        for source, message in cases:
            with self.subTest(source=source):
                self.bad(source, message)

    def test_structural_sum_patterns(self):
        self.good(FAMILIES + """
        Other: Type = enum { tag }
        Box = (A: Type) Type :: struct (value: A)
        Case = (A: Type) Type :: enum { wrap: A }

        from_record = (v: Box(Flag) | Box(Other)) Flag :: match v {
            (f: Flag) => f
            (x: Other) => .off
        }
        record_left: Eq<Flag, .on>(from_record({Box(Flag) :: (value: .on)})) = .refl
        record_right: Eq<Flag, .off>(from_record({Box(Other) :: (value: .tag)})) = .refl

        from_constructor = (v: Case(Flag) | Case(Other)) Flag :: match v {
            .wrap(x: Other) => .off
            .wrap(f: Flag) => f
        }
        constructor_left: Eq<Flag, .on>(from_constructor({Case(Flag) :: .wrap(.on)})) = .refl
        constructor_right: Eq<Flag, .off>(from_constructor({Case(Other) :: .wrap(.tag)})) = .refl

        all_records = (v: Box(Flag) | Box(Other)) Flag :: match v {
            (_) => .on
        }
        whole_sum = (v: Flag | Other) Flag | Other :: match v { whole => whole }
        """)

    def test_bare_sum_fallback_binding(self):
        data = self.good("""
        False: Prop = enum {}
        Not = (P: Prop) Prop :: struct (contradiction: (P) False)
        missing_middle: (P: Prop) P | Not(P) = axiom
        False.prove_anything = <P: Prop> (h: False) P :: match h {}

        double_negation_elim = (P: Prop) (not_not_p: Not(Not(P))) {
            p_or_not_p = missing_middle(P)
            match p_or_not_p {
                p: P => p
                not_p => {
                    false = not_not_p.contradiction(not_p)
                    False.prove_anything(false)
                }
            }
        }
        keep_whole = (P: Prop, Q: Prop) (v: P | Q) P | Q :: match v {
            p: P => p
            whole => match whole { p: P => p, q: Q => q }
        }
        """)
        proof = data["double_negation_elim"]
        self.assertEqual(proof["type"], "(P: Prop) (not_not_p: Not(Not(P))) P")
        self.assertEqual(list(map(source_names, proof["axioms"])), ["missing_middle"])
        self.bad(BOOL + """
        Other: Type = enum { tag }
        consume = (_: Other) Flag :: .off
        bad = (v: Flag | Other) Flag :: match v {
            .on => .on
            fallback => consume(fallback)
        }
        """, "type mismatch")

    def test_quotient_boundaries(self):
        declarations = (FIXTURES / "quotients.dt").read_text().split("constant =")[0]
        cases = [
            ("bad = (q: Quotient<Flag,R>) Flag :: match q { .intro(a) => a };", "requires a respect"),
            ("bad = (q: Quotient<Flag,R>) Flag :: match q { .intro(a) => a, respect (a,b,h) => .refl };",
             "constructor has type"),
            ("bad = (q: Quotient<Flag,R>) True :: match q { .intro(a) => .intro, respect (a,b,h) => h };",
             "do not take a respect"),
            ("bad = (q: Quotient<Flag,R>) Flag :: match q { .intro(a) => .off,respect (a,b,h) => .refl, respect (a,b,h) => .refl };", "duplicate respect"),
        ]
        for source, message in cases:
            with self.subTest(source=source):
                self.bad(declarations + source, message)
        fake = """
        Flag: Type = enum { on, off };
        True: Prop = enum { intro };
        Eq = <A: Type, a: A> enum (b: A): Prop { refl(x: A): Eq<A,a>(a) };
        R = (_: Flag, _: Flag) Prop :: True;
        bad = (q: quotient(Flag,R)) Flag :: match q {
          .intro(a) => .on,
          respect (a,b,h) => .refl,
        };
        """
        self.bad(fake, "Eq must have a carrier")
