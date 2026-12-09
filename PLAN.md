# Dependently typed language — implementation specification

Status: revised implementation plan; proposed, not compiler-tested. Audience: a coding agent. Language name, implementation stack and file extension are unspecified; follow repository conventions (`.dt` is provisional).

## 1. Mission, scope and trust boundary

Implement a minimal single-source-file language for the user's mathematical logic exercises. The language uses TypeScript-like arrows and bindings, contextual constructors, unary tuple-based functions, dependent types and Lean-style proof semantics. The user's own source file is the integration target. Deliver a VS Code extension with syntax highlighting and a Language Server Protocol (LSP) server for interactive editing of that same single-file language (see §16). Editor support must not expand the language or introduce cross-file name resolution. The broader goal is foundational expressive parity with Lean's kernel in a file beginning with `prelude`, not compatibility with all of Lean's frontend, tactics or libraries. Every foundational capability must have an expressible surface form; convenience elaboration need not solve every problem Lean's frontend solves.

The initial **user-visible environment is empty** except for language primitives (universes, functions, products, anonymous sums, inductive declaration/elimination forms, quotients, and explicit axioms). There is no initial logic library. `True`, `False`, `Not`, `Equiv`, `Exists`, `Forall`, equality, natural numbers and all other mathematical definitions must be declared in the user's file if needed. There are no namespaces, modules, imports, built-in numeric/string/Boolean values, arithmetic, overloaded operators, runtime execution, native code generation, effects, mutation, unchecked casts, tactics, type classes, or automatic currying. Decimal numerals in universe levels are the sole level-syntax exception, not term literals. Do not implement unrelated general-purpose programming features. Standalone test files may contain their own definitions; they are not a library and are never automatically imported.

Inspect the repository first. Preserve existing architecture where reasonable. If greenfield, prefer a Lean 4-backed frontend, ideally implemented in Lean so it can use its elaborator and kernel APIs. Pin the Lean version. Use the backend for actual checked inductive definitions, recursors, reduction, and universe validation. Backend libraries may be implementation machinery, but their names, assumptions and propositions must not become implicitly available to source programs. Maintain a separate source-name environment. Do not implement a new trusted kernel unless the repository explicitly calls for one. A different backend is acceptable only if it provides the required foundational semantics. Never use `sorry`, `admit`, synthetic axioms, unchecked declarations, arbitrary coercions, or fabricated proof terms to pass tests. Check every accepted declaration in the trusted kernel, including generated helpers. A text-only transpiler or parser is not sufficient.

## 2. Surface overview

The following is representative **user-written source**, not a compiler-provided library. Syntax-highlighted TypeScript fences are merely presentation.

```dtl
False: Prop = enum {};
True: Prop = enum { intro };
true: True = .intro;

Not = <P: Prop> Prop :: struct {
    proves_false: (P) False,
};

Equiv = <P: Prop, Q: Prop> Prop :: struct {
    forward: (P) Q,
    backward: (Q) P,
};

Exists = <A: Type, P: (A) Prop> Prop :: enum {
    intro: (witness: A, proof: P(witness)),
};

Forall = <A: Type, P: (A) Prop> Prop :: struct {
    prove: (a: A) P(a),
};

identity = <P: Prop> (p: P) p;
and_comm = <P: Prop, Q: Prop> (p: P, q: Q) (q, p);
or_collapse = <P: Prop> (v: P | P) P :: match v {
    p: P => p,
};

excluded_middle: <P: Prop> P | Not<P> = axiom;
```

## 3. Bindings and implicit dependent abstractions

The ordinary top-level declaration is `name [: TypeExpression] = expression;`. There is no declaration-level generic syntax: reject `identity<A: Type> = ...` rather than supporting a parallel form. No `def`, `fn`, `theorem` or declaration-level `axiom` keyword. Type annotations are optional if the RHS synthesizes a complete type. `axiom` is a special RHS permitted only with a complete explicit declaration type; it may inhabit any well-formed type. Report transitive dependencies on source axioms. Do not silently add classical assumptions.

```dtl
identity = (A: Type, x: A) A :: x;
identity_implicit = <A: Type> (x: A) x;
identity_annotated: <A: Type> (A) A = <A> (x) x;
excluded_middle: <P: Prop> P | Not<P> = axiom;
```

The first function receives an explicit dependent tuple. The other two use an implicit dependent binder group. There is no distinct generic type system: implicit parameters may be types, propositions, predicates, ordinary values, indices, proofs or functions. They are scoped left-to-right. A group `<A: Type, P: (A) Prop>` is one implicit input group, conceptually a dependent tuple. The elaborator creates a scoped metavariable for each component, respecting dependency order, and solves from subsequent explicit arguments and/or the expected result. An implicit group can appear inside types and expressions, not merely at the top level. A backend may represent grouped binders using a dependent telescope where this preserves source behavior; no source-level partial application of a group is exposed.

- `(x: A) e` abstracts a singleton explicit input; `<x: A> e` abstracts an implicit one. `<A> e` without annotations requires a corresponding expected implicit function type. An implicit type has the same binder syntax in type context.
- `f(x)` supplies one explicit input. Before explicit application, insert leading implicit groups as needed. `f<A, P>` explicitly supplies a whole implicit group, in declaration order. No partial group override, named arguments or placeholders in the first implementation. Successive groups may be supplied successively. Ordinary explicit functions do not accept angle applications.
- In a value-checking context, a polymorphic reference may be instantiated from the expected type (e.g. `forward: and_comm`); preserve the implicit abstraction if the expected type itself asks for one. Do not blindly instantiate every reference. An inferred binding without a constraining expected type may preserve an existing polymorphic value.
- Check generic/implicit bodies once with rigid abstract binders. Specialization does not re-elaborate union branches or injections. Inference is constraint solving, not proof search; higher-order inference is incomplete. If unresolved, request explicit group arguments or type annotations.
- Parameters that are types are ordinary terms at a universe. `P(a)` applies a predicate; `Forall<A, (a) (P(a), Q(a))>` passes a predicate lambda. An explicit parameter is not inferred just because its type is a universe.
- Nominal `struct`/`enum` definitions are declaration RHS forms, possibly beneath an abstraction prefix, as in §6. Their binders register a single parameterized inductive family, not fresh types on each call. Explicit parameter groups are allowed as well, with ordinary application instead of angle application.
- File-level names are case-sensitive. Declarations end with `;`; `//` comments are supported. Local lexical scopes may shadow names. No source namespace or qualified names. Except within `mutual` and inductive recursive references, declarations refer to earlier declarations only. `true` is an ordinary identifier.

## 4. Unary functions, applications and inference

Explicit functions map one tuple input to one result. No automatic currying, argument spreading or separate parameter-list type.

```dtl
swap = <P: Prop, Q: Prop> (p: P, q: Q) (q, p);
first = <A: Type, B: Type> (a: A, _: B) a;
choose: <P: Prop, Q: Prop> (P, Q) P = <P, Q> (p, _) p;
unit_identity: () () = () ();

pair: (True, True) = (true, true);
a = { (first, second) = pair; swap(first, second) };
b = swap(true, true);
// swap(true) fails because the input tuple has one element.
```

`f(a,b)`, `f(a)`, and `f()` pass tuples of arity two, one, and zero. `f(a)(b)` is valid when the first result is itself a function. `(A,B) C` takes a two-element tuple and `(A) (B) C` takes successive singleton tuples. The body extends to the right.

Lambda inputs are irrefutable patterns, not distinct parameter-list syntax. The same tuple, record and variable patterns used in matches can bind function arguments when irrefutable. Typed patterns may annotate individual components or the whole input. An unannotated lambda needs an expected input type; a typed lambda can synthesize its type, including its result when the body synthesizes one. Examples:

```dtl
identity = <A: Type> (x: A) x;
forall_apply = <A: Type, P: (A) Prop> (f: (a: A) P(a), a: A) P(a) :: f(a);
compose = <P: Prop, Q: Prop, R: Prop> (pq: (P) Q, qr: (Q) R) {(P) R} :: (p) qr(pq(p));
```

A dependent function `(a: A) P(a)` binds `a` in the output type. `(a: A, b: B(a)) C(a,b)` has one dependent tuple as input, whose components are in scope in the result; lower to a Pi over the tuple, with dependent projections substituted, or a semantically equivalent encoding. Keep the source distinction between one tuple input and successive functions even if some backend declarations use telescopes. A body ascription such as `(pattern) Result :: body` checks the body against the specified result type.

Blocks contain local definitions of the form `pattern [: type] = expr`, followed by the result expression. Use `{ () }` to yield unit. No mutation, arbitrary recursive self-reference, effects or early return. Recursion is provided through inductive elimination (§9). A type ascription `T :: expr` checks the expression against `T` and synthesizes `T`.

## 5. Tuples and dependent tuples

```dtl
pair: (True, True) = (true, true);
Witness = <A: Type, P: (A) Prop> Type :: (a: A, P(a));
```

`(A,B)` forms a product type, `(a,b)` a product value, `(a,b)` in pattern position destructures it. N-ary tuples are supported; nested tuples differ from flat ones. `()` is computational unit type/value (by context); `{x}` groups and `(x)` is a singleton tuple. Tuple lists allow trailing commas.

Named type entries bind their values in later entries, not record fields. `(a: A, proof: P(a))` is a dependent pair. Check left-to-right, substituting earlier values into later expected types; destructuring must preserve dependency. Supply expected element types when checking tuple literals, including nested implicit injections. Do not silently coerce an already synthesized tuple element-by-element; destructure and rebuild instead.

Nonempty all-proof tuples inhabit `Prop`. Mixed data/proof tuples inhabit the appropriate computational universe. This classification must be checked by the kernel (a mixed dependent tuple cannot be treated as a proof just to fit an annotation). Backend encodings may use generated inductives/products/dependent pairs, but must preserve arity, dependency, universe, and permitted elimination. Unit is computational; a user-defined `True` is separate.

### Proposal: one syntax for positional and named products

Use ordered `(…)` lists for product types, values, patterns and arguments. In a type, `label: A` names a slot of type `A`. In a value, `label: value` optionally spells out the name of the slot at that position. Every entry consumes one slot, and entries can mix named and unnamed spellings. For example, given `Flag: Type = enum { off, on }`:

```dtl
Pair: Type = (item: Flag, fallback: Flag)
pair: Pair = (.on, .off)
same: Pair = (item: .on, .off)
item = pair.item

get: (item: Flag, fallback: Flag) Flag = (x, _) x
result = get(.on, .off)
same_result = get(item: .on, fallback: .off)
```

With an expected product type, check every supplied name against its slot. For example, `(fallback: .off, item: .on)` is invalid at `Pair` because slot one is `item`. When a tuple literal synthesizes its own type, its supplied names become the labels in that type. Reject duplicate labels within a tuple. A named type entry also binds its component for use in later types and in a dependent function result. For `(witness: A, proof: P(witness))`, both `(a, p)` and `(a, proof: p)` check `p` against `P(a)`.

For structural tuples, labels are binder names and projection names supplied by the static type. `(A, B)` and `(first: A, second: B)` are definitionally equal, and an annotation can give an existing tuple projection names. A projection uses the label on the receiver's static type. Destructure positionally with `(x, y)` or `(x, _)` in a match, a local binding or a lambda input. Keep `x: A` in patterns as a typed binder, including existing sum patterns. An explicitly typed lambda such as `(x: A) x` can still synthesize its input type.

Keep `struct` for nominal single-constructor types, using the same tuple type body and construction syntax. The explicit sort still controls the nominal declaration. For example:

```dtl
Equiv = (P: Prop, Q: Prop) Prop :: struct (
  forward: (P) Q,
  backward: (Q) P,
)

equiv_refl = (P: Prop) Equiv(P, P) :: (
  forward: (p) p,
  backward: (p) p,
)
```

This preserves nominal identity, recursive structure declarations and the ability to declare a proposition with data fields, with elimination checked by the kernel. `()` is the empty product and constructs a zero-field struct when that struct is expected. A structural singleton keeps the existing `(x)` spelling, with `(label: x)` available for a named singleton. Braces serve grouping, blocks and the existing enum and match forms. `::` supplies a type when contextual constructors need one.

Use one tuple list grammar and elaborate `:` in context. An expected universe selects a product type. An expected tuple or struct selects a value. In an unannotated binding such as `t = (item: Flag)`, both interpretations may be possible because `Flag` is itself a value. Prefer a product type there to preserve existing named dependent aliases, and allow an expected type to select the literal. Carry structural labels through inference and aliases for projection and editor output while comparing types by the ordered component types and dependencies. Elaborate construction and destructuring of nominal structs using their kernel-checked constructors and eliminators.

Migrate record literals from braces to parentheses, ordering their entries as declared by the struct. Replace record patterns with positional patterns, inserting `_` for any omitted fields. Write struct bodies as `struct (field: A)` and empty record literals as `()`. Remove the brace record forms after migrating the exercises and checking optional labels, wrong-order errors, dependencies, typed sum patterns and kernel elimination restrictions.

## 6. Structures, enums, recursive and indexed families

```dtl
Flag: Type = enum { off, on };
Pair = <A: Type> Type :: struct { first: A, second: A };
Option = <A: Type> Type :: enum { none, some: A };
value: Option<Flag> = .some(.on);
record: Pair<Flag> = { first: .off, second: .on };

Nat: Type = enum { zero, succ: Nat };
List = <A: Type> Type :: enum {
    nil,
    cons: (A, List<A>),
};
```

These are illustrative declarations made in source files, not built-ins. Nominal definitions require a universe annotation, either `Name: Sort = enum/struct {...}` or under a binder prefix `Name = <...> Sort :: enum/struct {...}`. Non-nominal type-valued definitions are transparent aliases. The prefix is the same abstraction syntax, not declaration-level sugar; a terminal nominal RHS is specially elaborated as a family declaration. Allow explicit prefix groups too. A nominal definition is not a first-class runtime type generator.

- Record literals omit the type name. Check against the expected structure, exactly once per declared field, with dependent field types checked in declaration order. Allow projections `r.field` only if the backend permits elimination from that structure. Constructor names are local to each nominal type, not globally looked up. A contextual constructor `.tag` (nullary) or `.tag(payload)` requires an expected type or a usable type constraint. `.tag(a,b)` supplies one tuple payload. Unknown/ambiguous contextual names fail; use `::` to provide a type. Record patterns use `{ field: pattern }`.
- Named enums are tagged inductive families, including empty enums. A zero-field struct is inhabited. Empty matches are allowed where coverage has no possible cases and the result type is known. Constructor fields may be dependent. Flatten payload telescopes internally when needed, including proof constructors whose fields contain data.
- Support recursive, nested and mutually recursive inductives, strict positivity, valid parameter uniformity, universe conditions and constructor result checks. An unsupported form must fail explicitly; never encode it with an unchecked axiom. For recursion within a definition, the family name is in scope in its constructor types. Mutual declarations are grouped by `mutual { declaration; ... }`; register all family signatures before checking constructors. Reject arbitrary mutually recursive value bindings.

**Indexed families.** Distinguish fixed abstraction-prefix parameters from explicit indices introduced after `enum`. The constructor return type specifies an instance of the family. An indexed nullary constructor uses `tag: Result`; a payload constructor uses `tag(payloadType): Result` (payload binders in scope in result). In a non-indexed enum, `tag: Payload` retains its normal meaning. The indexed context distinguishes these cases; no guessing from identifier names.

```dtl
Eq = <A: Type, a: A> enum (b: A): Prop {
    refl: Eq<A, a>(a),
};

eq_refl = <A: Type> (a: A) Eq<A, a>(a) :: .refl;
eq_symm = <A: Type, a: A, b: A> (h: Eq<A, a>(b)) Eq<A, b>(a) :: match h {
        .refl => .refl,
    };

Vector = <A: Type> enum (n: Nat): Type {
    nil: Vector<A>(.zero),
    cons(m: Nat, head: A, tail: Vector<A>(m)):
        Vector<A>(.succ(m)),
};

head = <A: Type, n: Nat> (xs: Vector<A>(.succ(n))) A :: match xs {
        .cons(_, x, _) => x,
    };
```

`Eq<A,a>(b)` specializes implicit parameters with angles and applies the explicit index with parentheses. Index groups obey the unary tuple convention; payload binders can be flattened into backend constructor telescopes. Constructor checking must unify the actual constructor result with the expected indexed instance. Dependent matches refine indices and dependent locals; impossible cases may be omitted only when justified by the backend/elaboration, not because coverage was skipped. Support indexed families in both `Prop` and computational universes. The same declaration/constructor syntax is sufficient for equality; no built-in equality operator is needed.

## 7. Anonymous sums

`A | B` is an ordered, binary, internally tagged sum, not a normalized TypeScript union. Hidden alternatives have no source names or indices. `|` is left-associative. `A | B`, `B | A`, `A | A` and differently grouped sums are not definitionally equal merely by their logical relationships. Sum type equality uses ordered component definitional equality. Sums of propositions live in `Prop`; otherwise in an appropriate computational universe.

```dtl
inject = <P: Prop, Q: Prop> (p: P) P | Q :: p;
or_elim = <P: Prop, Q: Prop, R: Prop> (v: P | Q, pr: (P) R, qr: (Q) R) R :: match v {
        p: P => pr(p),
        q: Q => qr(q),
    };
```

**Injection:** when checking against expected sum `S`, prefer an expression already having type `S` by definitional equality. Otherwise find direct matching alternatives, then nested paths; prefer shortest successful paths. A contextual expression may be checked against candidate alternative types. Use isolated metavariable state for speculative checks. Insert a hidden injection only if checking succeeds. If equally preferred alternatives are definitionally equal at a proof-sum node, pick the first deterministically. Other equally preferred distinct paths are ambiguous; duplicate computational alternatives are ambiguous. Use checked ascription where it selects a path, or a named enum for distinguishable same-type alternatives. Example: `P | Q :: p` selects the inner alternative of `P | (P | Q)`. No subtyping, guessing, runtime type tests or user-visible hidden constructor spellings.

**Elimination:** a typed pattern `p: P` on a sum selects all still-uncovered direct alternatives definitionally equal to `P`. A tuple pattern `(p,q): (P,Q)` first selects that alternative then destructures the payload. For nested sums, match the inner sum type then its contents. A wildcard covers remaining alternatives. An untyped binding captures the whole scrutinee by default. If that interpretation fails in the final arm of a sum match, the binding can capture the payload of the remaining direct alternative when the resulting match is exhaustive. Compile typed patterns before generic specialization. Thus abstract `P` and `Q` remain separately matched even if both are instantiated to the same type later. In `Prop` the hidden tags cannot be observed by computation. Reject missing or fully unreachable arms. Tuple patterns may contain typed sum subpatterns. A typed pattern in non-sum position is an ordinary checked type annotation.

```dtl
or_collapse = <P: Prop> (v: P | P) P :: match v { p: P => p };
or_comm = <P: Prop, Q: Prop> (v: P | Q) Q | P :: match v {
    p: P => p,
    q: Q => q,
};
or_distribute = <P: Prop, Q: Prop, R: Prop> (p: P, qr: Q | R) (P,Q) | (P,R) :: match qr {
        q: Q => (p,q),
        r: R => (p,r),
    };
```

Propagate an expected result into every match branch; without one infer only when branch types agree definitionally (or dependent elimination supplies the type). Do not infer an arbitrary union from unrelated branch results. No `Or` definition, `.left` or `.right` is introduced by the compiler.

## 8. Universes and proof soundness

Use Lean-compatible predicative, noncumulative computational universes and impredicative, proof-irrelevant `Prop`. `Prop = Sort<0>`, `Type = Sort<1>`, `Type<1> = Sort<2>` and so on. `Sort<u>` allows abstraction across propositions and computational types. A universe has the next higher universe as its type; reject `Type: Type` as a typing judgment. Use the backend's universe arithmetic (including `max` and `imax` for Pi formation). `A: Type` is a small computational type, not an arbitrary proposition; `P: Prop` is a proposition. `(a: A) P(a)` inhabits `Prop` when every result does, even with a computational input.

**Universe polymorphism is required for foundational parity**, not just backend-internal bookkeeping. Concrete level notation and level variables must be expressible. The earlier discussion did not settle surface syntax for level binders; adopt the following minimal implementation default, document it, and keep levels separate from terms: a file-level `universe u, v;` introduces level names usable in `Sort<u>` and `Type<u>`; referenced level names are generalized on declarations. Level expressions allow decimal levels, variables, successor `succ(u)`, `max(u,v)` and `imax(u,v)` (only inside level syntax). Infer level instances from use and expected types; allow explicit postfix `f@<u,v>` when needed to select an entire universe instance, distinct from term implicit arguments `f<A,B>`. For indexed/mutual declarations preserve the same level parameters and constraints throughout generated helpers. These level forms are not ordinary numeric values, operators or functions. No `Type : Type` loophole or silent universe lifting.

Enforce definitional equality (including backend beta, delta, iota, zeta, eta and proof-irrelevance rules as applicable) and universe constraints. Do not identify types just because a proof of logical equivalence exists. Preserve kernel-authorized elimination from propositions: proof-to-proof elimination, empty elimination and permitted singleton elimination are allowed; arbitrary proof-to-data extraction is not. No proof irrelevance workaround via branch tags, structure projections, tuples or quotients.

For the user-defined `Exists` in §2, the constructor stores a witness and proof, but the existential itself is in `Prop`. It cannot generally be eliminated to extract a witness into computational data. The ordinary dependent tuple `(a:A,P(a))` is instead computational. The `Forall` and `Not` wrappers remain user-defined single-constructor propositions, with proof fields. Do not replace them with aliases on the user's behalf.

## 9. Pattern matching, dependent elimination and induction

No user-facing generated recursor API, no separate tactic language. Use one `match` form, with optional motive, branch-local `with` hypotheses, and supplementary family cases. Elaborate to actual kernel recursors or checked derived eliminators. The full form must be capable of expressing the backend's inductive elimination principles, not just simple nondependent folds.

```dtl
add = (a: Nat, b: Nat) Nat :: match a {
    .zero => b,
    .succ(k) with (result) => .succ(result),
};

nat_induction = <P: (Nat) Prop> (
    n: Nat,
    base: P(.zero),
    step: (k: Nat, ih: P(k)) P(.succ(k)),
) P(n) :: match n motive {(k) P(k)} {
    .zero => base,
    .succ(k) with (ih) => step(k, ih),
};
```

- Plain `match` is case analysis; `with` binds recursive eliminator results, not constructor payload fields. A recursive constructor field contributes the hypothesis prescribed by the kernel recursor. For ordinary direct recursive fields, one hypothesis per recursive field in declaration order. A function-valued recursive field can contribute a dependent function hypothesis; nested and mutual inductives follow actual generated recursor signatures, not a simplistic field-count algorithm. `with (ih)` is one grouped hypothesis, `(ih1,ih2)` several, `_` discards one. A branch may omit `with` to discard all of its hypotheses. Reject wrong count, types and hypotheses on nonrecursive fields. Match compilation may use the full recursor and ignore unused hypotheses.
- Recursive results use the chosen motive applied to the smaller recursive input; non-generalized captured variables are fixed. There is no implicit recursive call to the enclosing name. This suffices to express primitive structural recursion without adding a termination checker. More complex well-founded recursion can be defined/proved using user-defined accessibility and inductive elimination; general unrestricted recursive syntax is excluded.
- `match v motive {(x) P(x)} { ... }` supplies an explicit checked motive. Infer a nondependent motive from the expected result, or a dependent motive from a suitable expected type and scrutinee. If inference cannot safely abstract dependencies, require the explicit motive. For indexed families, the motive can take the dependent tuple `(indices, value)`, where `indices` is the index tuple. Its output universe must be allowed by the recursor. Each branch is checked against the motive at that constructor's result indices and constructor value.
- Dependent elimination must permit explicit abstraction/generalization of dependent locals through function-valued motives (and applying the resulting function). Automatic generalization of dependent locals is a convenience, not necessary to express all eliminators. Support indexed refinement and safe impossible-case analysis; provide an explicit motive route when automatic refinement fails. No unchecked equality transports or arbitrary eliminations from `Prop`.

Example of explicit dependent elimination, without built-in equality:

```dtl
transport = <A: Type, P: (A) Prop, a: A, b: A> (h: Eq<A,a>(b), p: P(a)) P(b) :: match h motive {((index), _) P(index)} {
            .refl => p,
        };
```

For an equality family fixed at `a`, the recursor motive sees the varying index and equality proof. The compiler must support this explicitly even when it chooses an equivalent proof-irrelevant backend motive internally.

**Multiple recursive fields:**

```dtl
Tree = <A: Type> Type :: enum {
    leaf: A,
    branch: (Tree<A>, Tree<A>),
};
mirror = <A: Type> (t: Tree<A>) Tree<A> :: match t {
    .leaf(a) => .leaf(a),
    .branch(l,r) with (il,ir) => .branch(ir,il),
};
```

**Mutual and nested elimination:**

```dtl
mutual {
    Tree: Type = enum { leaf, node: Forest };
    Forest: Type = enum { empty, cons: (Tree, Forest) };
}
mirror = (tree: Tree) Tree :: match tree motive {(_) Tree} {
    .leaf => .leaf,
    .node(forest) with (result) => .node(result),
}
and Forest motive {(_) Forest} {
    .empty => .empty,
    .cons(tree, rest) with (t,r) => .cons(t,r),
};
```

The mutual example is a separate fixture from the generic `Tree` example. `and FamilyInstance motive { (pattern) type } { ... }` supplies additional motive and minor premises for the recursor's remaining families, including nested auxiliary families. Identify them by instantiated family expression and recursor order (use order to disambiguate repeated instances); require all premises not derivable from the primary cases. For nested types such as a tree containing `List<Tree>`, use `and List<Tree> ...` with its list cases. The exact auxiliary hypothesis types and indexed motive domains come from the backend recursor and must be exposed in diagnostics. Support all valid recursor motive/minor-premise configurations, including function-valued recursive fields and mutual/nested indexed families. If a particular backend cannot express a required configuration through this syntax, report it as an unfinished parity requirement, not silently fall back to exposed `.rec` functions.

The compiler must never interpret `with` as access to arbitrary recursive calls. Reduction of a match on a constructor with hypotheses follows kernel iota computation; validate by definitional equality tests, not runtime evaluation.

## 10. Primitive quotients

Provide Lean-style primitive quotients (not an ordinary inductive encoding and not quotient types with arbitrary representative extraction). `quotient(A,R)` forms the quotient of `A: Sort<u>` by a relation `R: (A,A) Prop`; use the appropriate backend universe and its native quotient rules. `R` need not already be an equivalence relation. Related representatives are propositionally equal in the quotient; they do not become definitionally equal. A representative is introduced with the contextual constructor `.intro(a)`.

```dtl
Quotient = <A: Type, R: (A,A) Prop> Type :: quotient(A,R);
class_of = <A: Type, R: (A,A) Prop> (a: A) quotient(A,R) :: .intro(a);
```

The alias is optional, user-written. The primitive itself is universe-polymorphic. For compatibility with the user-defined `Eq` family in §6, provide the explicit source axiom:

```dtl
quotient_sound: <A: Type, R: (A,A) Prop, a: A, b: A> (R(a,b)) Eq<quotient(A,R), class_of<A,R>(a)>(class_of<A,R>(b)) = axiom;
```

This is an example of a user assumption, not an automatically inserted declaration. The user may generalize it over universes. Native quotient induction/lift and their kernel computation rules must exist independently of this axiom. Report any use of quotient soundness as an axiom dependency; no source access to a hidden `Quot.sound` is allowed.

**Equality integration (engineering default).** Lean's native quotient lift uses its canonical equality. Do not grant arbitrary user-defined inductives equality semantics based on a name. For the initial Lean-backed implementation, require a source-defined `Eq` with the validated identity-family signature/constructors of §6 (generalizable over universe levels) when checking `respect`; bridge this family's equality to kernel equality with a kernel-checked eliminator (reflexivity maps to reflexivity), or map the structurally validated definition to backend identity equality. Either route must preserve the user's constructor/elimination and reduction rules, universe parameters and axiom reporting. If mapping the explicit `quotient_sound` declaration to native quotient soundness rather than creating a distinct source axiom, validate the entire type and track the source name. Do not accept a malformed `Eq` or assume that a user-defined relation called `Eq` implies equality. The dependency on a validated source equality family is a proposed default; no equality library is injected. For nondependent lifts, the bridge must require no axioms. If another backend is used, it must provide equivalent primitive quotient computation.

**Elimination into `Prop`:** dependent induction works with the usual match and optional motive. No `respect` clause required.

```dtl
quotient_induction = <A: Type, R: (A,A) Prop,
    P: (quotient(A,R)) Prop> (
    q: quotient(A,R),
    prove: (a: A) P(.intro(a)),
) P(q) :: match q {
    .intro(a) => prove(a),
};
```

**Elimination into a computational sort:** a nondependent result type requires a compatibility proof via a `respect` clause in the match. The proof checks that the representative branch gives equal results for related representatives. Bind the two representatives and relation proof in that order; derive the expected equality from the actual elaborated representative branch, not from a separate unchecked function.

```dtl
lift = <A: Type, B: Type, R: (A,A) Prop> (
    q: quotient(A,R),
    f: (A) B,
    well_defined: (a: A, b: A, h: R(a,b)) Eq<B,f(a)>(f(b)),
) B :: match q {
    .intro(a) => f(a),
    respect (a,b,h) => well_defined(a,b,h),
};
```

Reject missing, invalid or duplicated `respect` clauses for computational elimination, and reject them on non-quotient matches or proposition-valued quotient matches (unnecessary). Require one exhaustive representative branch; elaborate to the actual quotient primitive. A bare `match q { .intro(a) => a }` cannot extract a representative into `Type`. Do not grant arbitrary dependent computational elimination: the simple respect clause is for constant computational motives. Native dependent quotient induction targets `Prop`; more general constructions may be derived through checked proofs when expressible, but are not new trusted rules. Quotient lift on an introduced representative must reduce by the native computation rule, not an axiom or ad hoc rewrite.

## 11. User-exercise acceptance examples

These examples belong in the user's one source file or self-contained test fixtures. No imports, automatic prelude, built-in definitions or name-based proof recognition. Use the definitions in §2 as explicit source declarations where needed. The examples are normative syntax/semantics targets, not compiler-tested code.

```dtl
exists_intro = <A: Type, P: (A) Prop> (a: A, proof: P(a)) Exists<A,P> :: .intro(a,proof);

exists_elim = <A: Type, P: (A) Prop, R: Prop> (
    e: Exists<A,P>, f: (a: A, proof: P(a)) R,
) R :: match e { .intro(a,proof) => f(a,proof) };

exists_map = <A: Type, P: (A) Prop, Q: (A) Prop> (
    e: Exists<A,P>, f: (a: A, proof: P(a)) Q(a),
) Exists<A,Q> :: match e {
    .intro(a,proof) => .intro(a,f(a,proof)),
};

forall_intro = <A: Type, P: (A) Prop> (f: (a: A) P(a)) Forall<A,P> :: { prove: f };

forall_elim = <A: Type, P: (A) Prop> (all: Forall<A,P>, a: A) P(a) :: all.prove(a);

forall_and = <A: Type, P: (A) Prop, Q: (A) Prop> (p: Forall<A,P>, q: Forall<A,Q>) Forall<A,(a) (P(a),Q(a))> :: {
        prove: (a) (p.prove(a),q.prove(a)),
    };

forall_to_exists = <A: Type, P: (A) Prop> (a: A, all: Forall<A,P>) Exists<A,P> :: .intro(a,all.prove(a));
```

The entire implicit group is supplied in `Exists<A,P>` and `Forall<A,P>`. When using functions like `forall_elim(all,a)`, infer the group from explicit inputs when possible. Inferring an arbitrary higher-order predicate from a single proof is not required; explicit application is the fallback.

```dtl
true_or_false: True | False = true;
false_or_true: False | True = true;
true_and_true: (True,True) = (true,true);
not_false: Not<False> = { proves_false: (f) f };
not_true_and_false: Not<(True,False)> = { proves_false: ((_,f)) f };

absurd = <P: Prop> (f: False) P :: match f {};
and_duplicate = <P: Prop> (p: P) (p,p);
implies_const = <P: Prop,Q: Prop> (p: P,_: Q) p;
modus_ponens = <P: Prop,Q: Prop> (p: P,pq: (P) Q) pq(p);
implies_trans = <P: Prop,Q: Prop,R: Prop> (pq: (P) Q,qr: (Q) R) {(P) R} :: (p) qr(pq(p));

or_assoc = <P: Prop,Q: Prop,R: Prop> (v: {P | Q} | R) P | {Q | R} :: match v {
        pq: P | Q => match pq { p: P => p, q: Q => q },
        r: R => r,
    };

and_comm_equiv = <P: Prop,Q: Prop> Equiv<(P,Q),(Q,P)> :: {
    forward: and_comm,
    backward: and_comm,
};

de_morgan = <P: Prop,Q: Prop> Equiv<Not<P | Q>,(Not<P>,Not<Q>)> :: {
    forward: (n) (
        { proves_false: (p) n.proves_false(p) },
        { proves_false: (q) n.proves_false(q) },
    ),
    backward: (np,nq) {
        proves_false: (v) match v {
            p: P => np.proves_false(p),
            q: Q => nq.proves_false(q),
        },
    },
};

double_negation = <P: Prop> (nn: Not<Not<P>>) P :: match excluded_middle<P> {
        p: P => p,
        np: Not<P> => absurd(nn.proves_false(np)),
    };

de_morgan_and = <P: Prop,Q: Prop> (n: Not<(P,Q)>) Not<P> | Not<Q> :: match (excluded_middle<P>,excluded_middle<Q>) {
        (p: P,q: Q) => absurd(n.proves_false((p,q))),
        (np: Not<P>,_) => np,
        (_,nq: Not<Q>) => nq,
    };
```

Also validate the other original exercises: both directions of distributivity, equivalence reflexivity/symmetry/transitivity, disjunction map and elimination, both negated conjunctions, and any additional exercises in the user's actual file. Classical examples depend on the user's explicit axioms; constructive examples do not. No `pack_args`/`unpack_args` are needed because multiple inputs are a tuple. If an existing user source file is available, adapt or check it according to repository instructions without overwriting it unexpectedly; fixtures are not a replacement for that integration target.

## 12. Parser and elaborator contract

Grammar sketch (not a mandatory parser implementation):

```text
file          := (declaration | mutualGroup | universeDecl separated by statementSep)* EOF
statementSep  := newline | ';'
declaration   := ident (':' typeExpr)? '=' expr
mutualGroup   := 'mutual' '{' (declaration separated by statementSep)+ '}'
universeDecl  := 'universe' ident (',' ident)*
block         := '{' (pattern (':' typeExpr)? '=' expr statementSep)* expr '}'
function      := functionInput expr                       // right associative
functionInput := '(' tupleContents? ')' | '<' binderOrPatternList '>'
union         := tighterExpr ('|' tighterExpr)*         // left associative
application   := primary (call | implicitArgs | projection | levelArgs)*
call          := '(' tupleContents? ')'
implicitArgs  := '<' tupleContents '>'
levelArgs     := '@<' levelList '>'
match         := 'match' expr motive? arms supplementary*
motive        := 'motive' '{' expr '}'
arm           := pattern ('with' '(' patternList ')')? '=>' expr
respectArm    := 'respect' '(' patternList ')' '=>' expr
arms          := '{' (arm | respectArm separated by commas or newlines)* '}'
supplementary := 'and' familyExpr motive arms
ascription    := typeExpr '::' expr
```

`struct`/`enum` nominal RHS, indexed enum signatures, and level expressions have their own small grammar. The parser shares the tuple grammar between tuple literals, explicit function inputs, and calls. A leading tuple followed by a body starts a function. A tuple after a callee passes arguments. Braces group expressions and enclose blocks.

A type position or expected universe selects Pi formation. An expected function type selects a function value. In an inferred value binding, a valid binder pattern defaults to a function value and requires enough input annotations to synthesize its type. A lambda can return types. Use a universe annotation to select a function type for an ambiguous alias. Nominal declarations recognize a terminal `Sort :: struct` or `Sort :: enum` beneath function inputs, and indexed enums also support `enum (indices): Sort`.

A block may end in a bare expression, following zero or more local definitions. A nonempty record literal uses named fields such as `{ field: value }`; empty braces require an expected record type. The match subject ends before `motive` or the arm block. Commas and newlines separate list entries. A line break after an operator that requires a right operand continues the expression. Start a function body on the same line as its input delimiter. Unions bind more tightly than `::`; group a function type with braces to use it on the left of `::`.

**Elaboration:** implement bidirectional inference/checking, scoped metavariables, capture-avoiding substitution, occurs checks, reduction as needed and unification using definitional equality. Maintain rigid abstract parameter contexts; speculate on sum injections with transactional constraints. Resolve contextual constructor names only against expected types or other actual constraints. Check tuple component dependencies left-to-right. Translate matches into checked recursors, respecting all motive/minor-premise signatures, coverage, positivity, and elimination restrictions. Do not use the backend's standard-library proof search or automatically select axioms. Maintain original declaration/constructor names for diagnostics and type printing. Allow a backend-term dump to aid debugging without exposing a recursor syntax to source programs.

The trusted core must cover universes and polymorphic levels, variables/constants, dependent functions, application, lets, inductive families, constructor/eliminator computation, definitional equality, explicit axioms, and primitive quotients. Products, anonymous sums, record projections, implicit groups, pattern compilation and contextual inference are checked frontend constructions, possibly via generated kernel-checked helpers. Audit transitive axiom dependencies of all helpers and source declarations. Any backend-specific additional logical axiom is forbidden unless it corresponds to an explicit source assumption; report rather than hide it. Kernel rejection is an error, not a signal to relax source rules or invent assumptions.

## 13. Tests and acceptance criteria

Build automated positive and negative fixtures, each a single file with all its own declarations. Test actual kernel checks and definitional computation, not runtime execution or string comparison of emitted code. A negative case must reach and fail at the relevant semantic boundary, not merely fail because its syntax is unimplemented.

| Area | Required checks |
|---|---|
| Empty environment | Referencing `True`, `False`, `Nat`, `Eq`, or a backend library name without a declaration fails; explicitly declaring those names works. Namespaces, imports, numeric term literals and old declaration generic suffixes are rejected. |
| Unary functions | `swap(pair)`, `swap(a,b)` and `swap((a,b))` are definitionally equivalent with typed source values; wrong tuple shape fails. Unit call, explicit returned functions, nested vs flat tuples, dependent tuple inputs work. |
| Implicit binders | Explicit and inferred groups, implicit arguments that are types/proofs/values/predicates, expected-type instantiation of a polymorphic reference, nested abstractions, and complete explicit override work. Partial groups and unresolved constraints fail. No re-elaboration after specialization. |
| Dependent quantifiers | All §11 quantifier proofs check, including predicate lambda arguments and inferred `forall_elim`; wrong witness fails, witness extraction into `Type` fails. |
| Contextual construction | Same tag in two types resolves by expected type. Unknown tag, missing field, wrong payload and unconstrained constructor fail. Dependent struct fields and projections check with permitted elimination. |
| Anonymous sums | Direct/nested injection, checked ascription, `P | P`, typed patterns, generic specialization, tuple injection, and nested match coverage work. Equally preferred distinct paths fail; duplicate computational injection fails; named same-payload enum works. No computational tag extraction from proof sums. |
| Coverage | Missing enum/sum case, fully unreachable arm, refutable lambda input, and unjustified missing indexed case fail. Empty match on uninhabited type succeeds when result is known. |
| Recursive inductives | User-defined `Nat`, `List`, `Tree`; reject negative recursion and invalid constructor parameters. Check constructor/recursor computation by a source equality proof. |
| Indexed families | `Eq` reflexivity, symmetry and transport; `Vector` head; dependent constructor index mismatch fails. Indexed motive checked at actual indices; wrong index or impossible-case claim fails. |
| Induction | Ordinary case analysis, `with` recursion, explicit dependent motive, multiple recursive fields, function-valued recursive field, mutual and nested families and their auxiliary motives. Wrong hypothesis count/type, invalid motive, nondecreasing/self reference fail. |
| Universes | `Sort<u>` abstraction across `Prop` and `Type`, multiple level instantiations, universe-polymorphic inductive declarations, `max`/`imax`, explicit overrides; invalid self-typing, impossible constraints and ill-scoped binders fail. |
| Quotients | Introduction, dependent proof induction, compatible computational lift, native lift reduction and explicitly declared soundness. Reject arbitrary representative extraction, invalid/missing respect, arbitrary dependent computational motive, and fake equality family. |
| Proof soundness | Reject nonpositive/malformed inductives, prohibited proof-to-data elimination, incorrect proof annotations, recursive self-inhabitation and annotation-free axiom. Accept permitted empty/singleton elimination; no hidden classical axioms. |
| Axiom reporting | Classical and quotient-soundness assumptions appear in transitive source reports only when used; constructive fixtures have no hidden dependencies. |
| VS Code / LSP | Syntax tokenization, hover, contextual completion, definition navigation, live diagnostics, unsaved edits and stale-result handling pass the editor acceptance tests in §16; editor and CLI share the same checker and source environment. |

Example negative declarations (each in its own fixture with prerequisites defined by source):

```dtl
wrong: False = .intro;

leak = <A: Type,P: (A) Prop> (e: Exists<A,P>) A :: match e { .intro(a,_) => a };

wrong_witness = <A: Type,P: (A) Prop> (a: A,b: A,p: P(a)) Exists<A,P> :: .intro(b,p);

ambiguous = <P: Prop,Q: Prop,R: Prop> (p: P) {P | Q} | {P | R} :: p;

incomplete = <P: Prop,Q: Prop> (v: P | Q) P :: match v { p: P => p };

loop: False = loop;
Bad: Type = enum { intro: (Bad) False };
U: Type = Type;

unwrap = <A: Type,R: (A,A) Prop> (q: quotient(A,R)) A :: match q { .intro(a) => a };
```

Test definitional reduction using an equality family and reflexivity rather than built-in numbers or evaluator. E.g. in a fixture defining `Nat`, `Eq` and `add`:

```dtl
add_computes: Eq<Nat,add(.succ(.zero),.zero)>(.succ(.zero)) = .refl;
```

Also test universe-general identity, e.g. `universe u; id = <A: Sort<u>> (x: A) x;`, at both proof and data universes. The syntax for universe specialization is an explicit engineering default described in §8. Test native quotient lift reduction with a constant branch whose respect proof is reflexivity. For mutual/nested induction, include a concrete source proof requiring the generated recursive hypotheses, not just parser acceptance of supplementary cases.

Diagnostics must include file/line/column, expected and actual type where known, and useful reason. For ambiguous injections show alternative types/paths, not hidden constructor names. For induction show expected motive or hypothesis types; for quotient lifting show the required compatibility equality; for proof elimination explain the restriction. Print inferred declaration types and implicit binders in source syntax where possible. Never suggest untrusted casts or hidden axioms as automatic fixes.

## 14. Implementation sequence and definition of done

Implement in vertical slices; each slice is runnable and tested. The user's one source file is the primary integration target. The ordering is about engineering dependencies, not about deferring required foundational capabilities indefinitely.

1. **Foundation and empty environment:** inspect repo; pin backend; lexer/parser with spans, unified declarations, universe/sort checking, variables, dependent Pi/lambda/application, definitions, explicit axioms, CLI and source-name isolation. Implement universe levels early; test no standard-library leakage.
2. **Dependent input and elaboration:** unary calls, tuples and dependent tuples, implicit abstractions/groups, inference/ascription, local blocks and irrefutable patterns. Expected-type checking and higher-order predicate constraints.
3. **Inductive declarations:** ordinary and recursive structs/enums, contextual constructors, dependent fields, positivity, projections, proof elimination restrictions, case analysis. Introduce indexed families and constructor result refinement.
4. **Anonymous sums and user exercises:** implicit injection, typed patterns, overlap rules, coverage, nested sums; run all propositional and predicate exercises in one-file contexts. This is the immediate user-project checkpoint, not the end of foundational parity.
5. **General inductive elimination:** `with`, explicit `motive`, dependent index refinement, function-valued recursive hypotheses, `mutual` and nested families with `and` supplementary motives/cases. Validate reduction and full recursor expressibility without exposing a recursor API. Complete universe-polymorphic versions of these features.
6. **Quotients:** native formation, introduction, proof induction and compatible computational lifting, validated equality bridge, explicit source soundness axiom and native computation. Audit the kernel dependency boundary.
7. **Editor tooling:** establish the VS Code language registration and TextMate grammar early; implement the language server alongside the compiler source-span and elaboration metadata work. Complete hover, context-sensitive completion, go-to-definition, live diagnostics and editor integration tests (§16).
8. **Hardening:** run all positive/negative fixtures; inspect proof terms and transitive axiom dependencies; compare against actual user file; document all deviations, unresolved syntax/semantics and unsupported backend configurations. Add regression tests.

Deliver source code, reproducible build, automated tests and a README with setup and exact invocation, plus a locally installable VS Code extension (`.vsix`) and its language server. Document building, launching and debugging the extension and selecting the language-server executable. At minimum `check <file>` returns success only when every declaration passes the trusted checker; provide inferred-type and axiom-dependency reporting (option names may follow repo conventions). No runtime or code-generation deliverable. Do not introduce a library, import system or unrelated sample project. Do not overwrite unrelated user files. If the actual user file is missing from the repository, say so and use self-contained exercise fixtures until supplied; do not pretend to have checked it.

**Completion gates:** (a) the user's exercise file checks without hidden assumptions or accidental library names; (b) all required positive/negative fixtures pass; (c) every listed foundational capability has a working checked surface representation, including mutual/nested/indexed recursor configurations, universe polymorphism and primitive quotient reduction; (d) the VS Code extension installs and all editor acceptance tests in §16 pass. Matching Lean's complete elaboration heuristics or source syntax is not a requirement. Do not claim foundational parity if a required kernel capability has no expressible surface form. If incomplete, report which gate or tests failed and exactly what is missing; do not silently weaken this plan.

## 15. Explicit design choices and remaining risks

Agreed design: single file; no initial logic library or term literals; unified bindings; symmetric arrow syntax; one explicit input value (possibly a dependent tuple); type inference from values; implicit dependent abstractions in place of declaration-level generics; contextual record/enum names; unnamed ordered anonymous sums; explicit user-defined `Not`, `Equiv`, `Exists`, `Forall`; induction integrated into `match` via `with` and `motive`, supplementary `and` cases, and primitive quotient elimination via `respect`. No user-facing generated recursors.

Engineering defaults not separately agreed: universe declaration/level instantiation spelling (§8), all-or-none implicit group override, unit in `Type`, direct-then-shortest injection and deterministic duplicate proof injections, level-polymorphic kernel bridge for validated source equality in quotients, indexed constructor grammar and recursor auxiliary-family disambiguation. The Lean-backed frontend remains a recommendation conditional on the repository. Document any implementation choice that changes a proposed default; do not add parallel syntax without a demonstrated necessity.

Known implementation risks: typed matching and implicit injections must use stable abstract binders; dependent motive inference is incomplete and needs the explicit route; source-unary semantics must survive backend telescope lowering; nested/mutual recursor premise mapping and universe generalization require careful tests; quotient equality must be kernel-validated; no library assumptions may leak through helpers. These are implementation requirements, not features to mock or omit. This specification describes a proposed language and has not been validated against a completed compiler.


## 16. VS Code extension and language server

Deliver a VS Code extension specifically for this language, with syntax highlighting and an LSP server providing hover information, autocomplete, jump to definition, and live compiler diagnostics. The extension is an editing interface for the single-file proof checker; it does not add modules, imports, a standard library, tactics, proof search or new language syntax. Use the repository's language name and file extension; if none exists, use the provisional `.dt` extension consistently.

### 16.1 Extension and syntax highlighting

- Register the language ID, file extension, language configuration and a TextMate grammar. Highlight source immediately, without waiting for a language server or a successful type check. Use standard theme-compatible scopes rather than hard-coded colors.
- Highlight comments, identifiers, `Prop`, `Type`, `Sort`, `universe`, `enum`, `struct`, `mutual`, `match`, `motive`, `with`, `and`, `respect`, `quotient`, `axiom`, `::` ascriptions, match-arm arrows, union separators, implicit binders and applications, contextual constructor tags, fields, tuple delimiters and universe levels. Distinguish declaration, binder, constructor and field names where lexical context permits. Treat decimal numerals as valid only in level syntax.
- Configure comment toggling, bracket matching and sensible auto-closing/indentation. Angle brackets must work with nested implicit arguments and `=>`; do not treat the arrow's `>` as a closing angle bracket. Highlight incomplete or invalid source without losing the rest of the file. Semantic tokens are optional; if supplied, derive them from the compiler's resolved symbols, not a separate type system.

### 16.2 Architecture and document lifecycle

Implement a language server over standard LSP JSON-RPC, preferably using the compiler's existing implementation stack and a thin VS Code language-client extension. A separate server process over stdio is the default; a different transport is acceptable if justified. Pin compatible dependencies. Reuse the CLI's parser, elaborator, trusted checker, type printer, diagnostic engine and source-name isolation. Do not build a second approximate type checker inside the extension.

Support `initialize`, `initialized`, `shutdown`, `exit`, `textDocument/didOpen`, `didChange`, `didClose` and the four feature paths below. Analyze the current in-memory buffer, including unsaved text. Full document synchronization and debounced whole-file rechecking are sufficient initially; incremental elaboration is optional. Maintain independent state for each open document; opening a second file must not make its declarations available to the first. Track document versions, cancel or supersede obsolete work, and avoid publishing stale diagnostics or returning stale semantic results. Clear diagnostics on close. Use the negotiated LSP position encoding (UTF-16 by default), with correct conversion from compiler source offsets.

Preserve source metadata through parsing and elaboration: spans for declaration names, local binders, patterns, constructors, record fields and reference occurrences; resolved symbol identities and definition locations; lexical scopes; synthesized and expected types; inferred implicit arguments; and source-level diagnostics. Shadowed names must resolve by identity, not spelling. Generated backend helpers and recursors should not leak into the user-facing symbol table or type display. On malformed or incomplete documents, recover and retain verified information from unaffected declarations where safe. Mark unavailable information as such; do not present unchecked or stale terms as kernel-verified proofs.

### 16.3 Required LSP features

| Feature / request | Required behavior |
|---|---|
| Hover — `textDocument/hover` | Show a declaration's source name and declared or inferred type, including implicit binders and dependent tuple/function types. Show local binder types, resolved constructor payload/result types, field types and the instantiated type of a reference or application when available. For induction hypotheses, show their actual motive-dependent types. Render types in the proposed language's syntax, not raw backend terms. Where available, distinguish explicit axioms and show transitive source-axiom dependencies of checked declarations. |
| Autocomplete — `textDocument/completion` | Offer valid language keywords and primitives, earlier accessible declarations and lexically scoped local binders, including implicit parameters and induction hypotheses. After `.`, suggest constructors of the expected enum or quotient type; after a receiver's `.`, suggest its valid projections. In expected record contexts, suggest missing fields; when expected-type information is available, prioritize compatible values and constructors. Do not suggest out-of-scope names, unrelated enum tags, backend library definitions or generated recursors. If context is unresolved, fall back to safe lexical suggestions rather than guessing a type. |
| Jump to definition — `textDocument/definition` | Resolve references to their exact source declaration or binder, including shadowed locals, implicit parameters, dependent tuple binders, typed match patterns, induction hypotheses, contextual constructors and field projections. Use the enclosing user declaration/field/tag rather than a generated backend symbol. Return an appropriate source location or no result for a primitive without a source definition. Navigation is within the current file only. |
| Diagnostics — `textDocument/publishDiagnostics` | Publish parser, elaborator and kernel errors with precise ranges, source-level expected/actual types and meaningful explanations as in §13. Include missing match cases, ambiguous injections, unresolved implicit arguments, positivity violations, invalid proof elimination, wrong dependent witnesses and quotient compatibility failures. Diagnostics update while typing and clear when fixed. Explicit, well-typed axioms are not errors. |

Completion inserts legal surface syntax, not placeholders masquerading as proofs. Simple syntax snippets are acceptable when they produce editable source; automated proof synthesis is not required. Hover and completion must be useful for partially written code whenever the known context supports them. No feature may silently introduce an assumption or change what the CLI accepts.

### 16.4 Editor acceptance tests and deliverables

Use automated grammar/tokenization tests and LSP integration tests against the real server; also include a VS Code extension-host smoke test or documented reproducible manual installation and interaction check. Use self-contained source fixtures (including the user's exercise file if available), never an implicitly loaded logic library. At minimum verify:

- Syntax highlighting covers implicit arrows, nested angle arguments, dependent tuples, contextual constructors, typed patterns, induction, quotient clauses and comments, including incomplete input.
- Hover shows the inferred type of `identity = <P: Prop> (p: P) p;`, the type of `p`, and the dependent proof type in an `Exists` constructor or match. Hover on a `with` hypothesis shows the motive instantiated at the recursive field. Hover on an axiom identifies it as such.
- Completion in an empty document offers only primitives/keywords; after user declarations it offers in-scope names. Test contextual `.intro`, `.refl`, record fields, receiver projections, local shadowing and absence of backend names. Test completion with incomplete syntax and an expected type.
- Go-to-definition lands on the exact declaration, local binder, constructor tag or field definition, including a shadowed binder and a dependent pattern. Built-in primitives without source spans return no invented location.
- Editing a valid proof to contain the wrong witness or an ambiguous injection publishes a diagnostic; correcting the unsaved buffer clears it. Rapid edits do not publish old results. Unicode comments before a symbol do not shift hover/definition ranges. Two open files remain semantically isolated.
- CLI and editor agree on valid and invalid complete documents and use the same trusted checker; incomplete buffers never create accepted declarations by means of placeholders.

Deliver extension source, grammar and configuration files, language-server source or shared compiler integration, automated tests, reproducible local build/package instructions, and a `.vsix` that can be installed without publishing to the Marketplace. Include instructions for running the extension in VS Code's Extension Development Host and for configuring a locally built server. Use the shared source formatter for Format Document. Marketplace publishing, cross-file navigation, rename, semantic tokens, code actions, inlay hints and a dedicated proof-goal panel are outside the required scope.

