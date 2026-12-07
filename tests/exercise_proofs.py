"""Proofs used only to test the statements of the unfinished exercises."""

PROOFS = {
    "forall_true": "(A: Type) => { prove: _ => true }",
    "forall_apply": "<A> => P => all => all.prove",
    "forall_map": "<A> => P => Q => map => all => { prove: a => map.prove(a)(all.prove(a)) }",
    "forall_and": """<A> => P => Q => both => {
        prove: a => { left: both.left.prove(a), right: both.right.prove(a) },
    }""",
    "exists_true": "<A> => a => .intro(a,true)",
    "exists_intro": "<A> => P => a => proof => .intro(a,proof)",
    "exists_map": """<A> => P => Q => all => e => match e {
        .intro(a,proof) => .intro(a,all.prove(a)(proof)),
    }""",
    "exists_elim": "<A> => P => R => e => f => match e { .intro(a,p) => f(a)(p) }",
    "forall_to_exists": "<A> => P => a => all => .intro(a,all.prove(a))",
    "forall_exists_apply": """<A> => P => Q => all => e => match e {
        .intro(a,proof) => .intro(a,all.prove(a)(proof)),
    }""",
    "exists_and_left": """<A> => P => Q => e => match e {
        .intro(a,both) => { left: .intro(a,both.left), right: .intro(a,both.right) },
    }""",
    "exists_or": """<A> => P => Q => {
        forward: e => match e {
            .intro(a,porq) => match porq {
                .left(p) => .left(.intro(a,p)),
                .right(q) => .right(.intro(a,q)),
            },
        },
        backward: e => match e {
            .left(ep) => match ep { .intro(a,p) => .intro(a,.left(p)) },
            .right(eq) => match eq { .intro(a,q) => .intro(a,.right(q)) },
        },
    }""",
    "forall_and_equiv": """<A> => P => Q => {
        forward: all => {
            left: { prove: a => all.prove(a).left },
            right: { prove: a => all.prove(a).right },
        },
        backward: forall_and<A>(P)(Q),
    }""",
    "not_exists": """<A> => P => {
        forward: no => { prove: a => { proves_false: p => no.proves_false(.intro(a,p)) } },
        backward: all => { proves_false: e => match e {
            .intro(a,p) => all.prove(a).proves_false(p),
        } },
    }""",
    "exists_not_implies_not_forall": """<A> => P => e => {
        proves_false: all => match e { .intro(a,np) => np.proves_false(all.prove(a)) },
    }""",
    "forall_not_implies_not_exists": "<A> => P => not_exists<A>(P).backward",
    "not_forall_implies_exists_not": """<A> => P => no => match summon(Exists<A>(a => Not(P(a)))) {
        .left(e) => e,
        .right(ne) => False.summon(no.proves_false({
            prove: a => match summon(P(a)) {
                .left(p) => p,
                .right(np) => False.summon(ne.proves_false(.intro(a,np))),
            },
        })),
    }""",
    "not_forall": """<A> => P => {
        forward: not_forall_implies_exists_not<A>(P),
        backward: exists_not_implies_not_forall<A>(P),
    }""",
    "eq_refl": "<A> => a => .refl",
    "eq_symm": "<A> => a => b => h => match h { .refl => .refl }",
    "eq_trans": "<A> => a => b => c => hab => hbc => match hbc { .refl => hab }",
    "eq_congr": "<A,B> => f => a => b => h => match h { .refl => .refl }",
    "eq_subst": "<A> => P => a => b => h => p => match h { .refl => p }",
    "equality_is_equivalence": """A => {
        reflexive: { prove: eq_refl<A> },
        symmetric: { prove: eq_symm<A> },
        transitive: { prove: eq_trans<A> },
    }""",
    "symmetric_transitive": """<A> => R => symm => trans => a => b => h =>
        trans.prove(a)(b)(a)(h)(symm.prove(a)(b)(h))""",
}
