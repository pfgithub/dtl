namespace MyTest

inductive False : Prop
inductive True : Prop where
  | intro : True

theorem true: True := True.intro

structure And (P Q : Prop) : Prop where
  left: P
  right: Q

inductive Or (P Q : Prop) : Prop where
  | left: P → Or P Q
  | right: Q → Or P Q

structure Not (P: Prop) : Prop where
  proves_false: P → False

-- given Or<P,Q> and P->R and Q->R, prove R
theorem Or.elim (P Q R : Prop) : Or P Q → (P → R) → (Q → R) → R :=
  fun or_p_q p_implies_r q_implies_r =>
    Or.rec or_p_q
      (left := fun p => p_implies_r p)
      (right := fun q => q_implies_r q)

theorem true_or_false : Or True False :=
  Or.left True.intro

theorem not_true_and_false: Not (And True False) :=
  {proves_false := fun p => p.right}

theorem False.elim (P : Prop) : False → P :=
  fun h => nomatch h

axiom excluded_middle (P : Prop) : Or P (Not P)




-- exercises


theorem true_and_true : And True True :=
  {left := true, right := true}

theorem false_or_true : Or False True :=
  Or.right true

theorem not_false_and_true : Not (And False True) :=
  {proves_false := fun and_false_true => and_false_true.left}

theorem not_false : Not False :=
  {proves_false := fun false => false}

theorem and_comm {P Q : Prop} :
  And P Q → And Q P :=
  fun and_p_q => {left := and_p_q.right, right := and_p_q.left}

theorem and_duplicate (P : Prop) :
  P → And P P :=
  fun p => {left := p, right := p}

theorem implies_self (P : Prop) :
  P → P :=
  fun p => p

theorem implies_const (P Q : Prop) :
  P → Q → P :=
  fun p _ => p

theorem implies_trans (P Q R : Prop) :
  (P → Q) → (Q → R) → (P → R) :=
  fun p_implies_q q_implies_r => fun p => q_implies_r (p_implies_q p)

theorem modus_ponens (P Q : Prop) :
  And P (P → Q) → Q :=
  fun and_p_pimpliesq =>
    let p := and_p_pimpliesq.left
    let p_implies_q := and_p_pimpliesq.right
    p_implies_q p

theorem curry (P Q R : Prop) :
  (And P Q → R) → (P → Q → R) :=
  fun and_p_q_implies_r =>
    fun p q =>
      and_p_q_implies_r {left := p, right := q}

theorem uncurry (P Q R : Prop) :
  (P → Q → R) → (And P Q → R) :=
  fun p_q_implies_r =>
    fun and_p_q =>
      p_q_implies_r and_p_q.left and_p_q.right

theorem or_comm {P Q : Prop} :
  Or P Q → Or Q P :=
  fun or_p_q =>
    Or.rec or_p_q
      (motive := fun _ => Or Q P)
      (left := fun left => Or.right left)
      (right := fun right => Or.left right)

theorem or_collapse (P : Prop) :
  Or P P → P :=
  fun or_p_p =>
    Or.rec or_p_p
      (left := fun left => left)
      (right := fun right => right)

theorem or_map (P Q R S : Prop) :
  (P → R) → (Q → S) → Or P Q → Or R S :=
  fun p_implies_r q_implies_s or_p_q =>
    Or.rec or_p_q
      (left := fun left: P => Or.left (p_implies_r left))
      (right := fun right: Q => Or.right (q_implies_s right))

theorem or_assoc (P Q R : Prop) :
  Or (Or P Q) R → Or P (Or Q R) :=
  fun or_orpq_r =>
    Or.rec or_orpq_r
      (left := fun or_p_q: Or P Q =>
        Or.rec or_p_q
          (left := fun p => Or.left p)
          (right := fun q => Or.right (Or.left q))
      )
      (right := fun r: R =>
        Or.right (Or.right r)
      )

theorem or_distribute {P Q R : Prop} :
  And P (Or Q R) → Or (And P Q) (And P R) :=
  fun {left := p, right := or_q_r} =>
    Or.rec or_q_r
      (left := fun q => Or.left {left := p, right := q})
      (right := fun r => Or.right {left := p, right := r})

structure Equiv (P Q : Prop) : Prop where
  forward : P → Q
  backward : Q → P

theorem equiv_refl (P : Prop) :
  Equiv P P :=
  {
    forward := fun p => p,
    backward := fun p => p,
  }

theorem equiv_symm (P Q : Prop) :
  Equiv P Q → Equiv Q P :=
  fun equiv_p_q => {
    forward := equiv_p_q.backward,
    backward := equiv_p_q.forward,
  }

theorem equiv_trans (P Q R : Prop) :
  Equiv P Q → Equiv Q R → Equiv P R :=
  fun equiv_p_q equiv_q_r => {
    -- p implies r
    forward := fun p => equiv_q_r.forward (equiv_p_q.forward p)
    -- r implies p
    backward := fun p => equiv_p_q.backward (equiv_q_r.backward p)
  }

theorem and_comm_equiv (P Q : Prop) :
  Equiv (And P Q) (And Q P) :=
  {
    -- and_p_q implies and_q_p
    forward := and_comm
    -- and_q_p implies and_p_q
    backward := and_comm
  }

theorem or_comm_equiv (P Q : Prop) :
  Equiv (Or P Q) (Or Q P) :=
  {
    forward := or_comm
    backward := or_comm
  }

theorem distributivity (P Q R : Prop) :
  Equiv
    (And P (Or Q R))
    (Or (And P Q) (And P R)) :=
  {
    -- [P, Q | R] implies [P, Q] | [P, R]
    forward := or_distribute
    -- [P, Q] | [P, R] implies [P, Q | R]
    backward := Or.rec
      (left := fun and_p_q => {left := and_p_q.left, right := Or.left and_p_q.right})
      (right := fun and_p_r => {left := and_p_r.left, right := Or.right and_p_r.right})
  }

theorem de_morgan (P Q : Prop) :
  Equiv
    (Not (Or P Q))
    (And (Not P) (Not Q)) :=
  {
    -- Not<P | Q> implies [Not<P>, Not<Q>]
    forward := fun not_p_q =>
      {
        -- Not<P>
        left := {
          proves_false := fun pretend_p =>
            not_p_q.proves_false (Or.left pretend_p)
        },
        -- Not<Q>
        right := {
          proves_false := fun pretend_q =>
            not_p_q.proves_false (Or.right pretend_q)
        },
      }
    -- [Not<P>, Not<Q>] implies Not<P | Q>
    backward := fun {left := not_p, right := not_q} =>
      {
        proves_false := fun pretend_p_or_q =>
          match pretend_p_or_q with
          | Or.left pretend_p => not_p.proves_false pretend_p
          | Or.right pretend_q => not_q.proves_false pretend_q
      }
  }

axiom summon (P : Prop) : Or P (Not P)

theorem False.summon {P : Prop} : False → P :=
  fun h => nomatch h

theorem double_negation_elim (P : Prop) :
  Not (Not P) → P :=
  fun not_not_p =>
    let p_or_not_p := summon P
    match p_or_not_p with
    | Or.left p => p
    | Or.right not_p =>
      let false := not_not_p.proves_false not_p
      false.summon

theorem de_morgan_and (P Q : Prop) :
  Not (And P Q) → Or (Not P) (Not Q) :=
  fun not_and_pq =>
    let p_or_not_p := summon P
    let q_or_not_q := summon Q
    match p_or_not_p, q_or_not_q with
    | Or.left p, Or.left q =>
      let false :=
        not_and_pq.proves_false {left := p, right := q}
      false.summon
    | Or.right not_p, Or.left _ =>
      Or.left not_p
    | _, Or.right not_q =>
      Or.right not_q

inductive Exists {A : Type} (P : A → Prop) : Prop where
  | intro (witness : A) (proof : P witness) : Exists P

structure Forall {A : Type} (P : A → Prop) : Prop where
  prove : (a : A) → P a




theorem forall_true (A : Type) :
  Forall (fun _ : A => True) :=
  sorry

theorem forall_apply {A : Type} (P : A → Prop) :
  Forall P → (a : A) → P a :=
  sorry

theorem forall_map {A : Type} (P Q : A → Prop) :
  Forall (fun a => P a → Q a) →
  Forall P →
  Forall Q :=
  sorry

theorem forall_and {A : Type} (P Q : A → Prop) :
  And (Forall P) (Forall Q) →
  Forall (fun a => And (P a) (Q a)) :=
  sorry


theorem exists_true {A : Type} (a : A) :
  Exists (fun _ : A => True) :=
  sorry

theorem exists_intro {A : Type} (P : A → Prop) :
  (a : A) → P a → Exists P :=
  sorry

theorem exists_map {A : Type} (P Q : A → Prop) :
  Forall (fun a => P a → Q a) →
  Exists P →
  Exists Q :=
  sorry

theorem exists_elim {A : Type} (P : A → Prop) (R : Prop) :
  Exists P →
  ((a : A) → P a → R) →
  R :=
  sorry



theorem forall_to_exists {A : Type} (P : A → Prop) :
  A → Forall P → Exists P :=
  sorry

theorem forall_exists_apply {A : Type} (P Q : A → Prop) :
  Forall (fun a => P a → Q a) →
  Exists P →
  Exists Q :=
  sorry

theorem exists_and_left {A : Type} (P Q : A → Prop) :
  Exists (fun a => And (P a) (Q a)) →
  And (Exists P) (Exists Q) :=
  sorry

theorem exists_or {A : Type} (P Q : A → Prop) :
  Equiv
    (Exists (fun a => Or (P a) (Q a)))
    (Or (Exists P) (Exists Q)) :=
  sorry

theorem forall_and_equiv {A : Type} (P Q : A → Prop) :
  Equiv
    (Forall (fun a => And (P a) (Q a)))
    (And (Forall P) (Forall Q)) :=
  sorry



theorem not_exists {A : Type} (P : A → Prop) :
  Equiv
    (Not (Exists P))
    (Forall (fun a => Not (P a))) :=
  sorry

theorem exists_not_implies_not_forall {A : Type} (P : A → Prop) :
  Exists (fun a => Not (P a)) →
  Not (Forall P) :=
  sorry

theorem forall_not_implies_not_exists {A : Type} (P : A → Prop) :
  Forall (fun a => Not (P a)) →
  Not (Exists P) :=
  sorry



theorem not_forall_implies_exists_not {A : Type} (P : A → Prop) :
  Not (Forall P) →
  Exists (fun a => Not (P a)) :=
  sorry

theorem not_forall {A : Type} (P : A → Prop) :
  Equiv
    (Not (Forall P))
    (Exists (fun a => Not (P a))) :=
  sorry




inductive Eq {A : Type} (a : A) : A → Prop where
  | refl : Eq a a


theorem eq_refl {A : Type} (a : A) :
  Eq a a :=
  sorry

theorem eq_symm {A : Type} (a b : A) :
  Eq a b → Eq b a :=
  sorry

theorem eq_trans {A : Type} (a b c : A) :
  Eq a b → Eq b c → Eq a c :=
  sorry

theorem eq_congr {A B : Type} (f : A → B) (a b : A) :
  Eq a b → Eq (f a) (f b) :=
  sorry

theorem eq_subst {A : Type} (P : A → Prop) (a b : A) :
  Eq a b → P a → P b :=
  sorry




def Relation (A : Type) : Type :=
  A → A → Prop

structure Reflexive {A : Type} (R : Relation A) : Prop where
  prove : (a : A) → R a a

structure Symmetric {A : Type} (R : Relation A) : Prop where
  prove : (a b : A) → R a b → R b a

structure Transitive {A : Type} (R : Relation A) : Prop where
  prove : (a b c : A) → R a b → R b c → R a c

structure EquivalenceRelation {A : Type}
    (R : Relation A) : Prop where
  reflexive : Reflexive R
  symmetric : Symmetric R
  transitive : Transitive R






theorem equality_is_equivalence (A : Type) :
  EquivalenceRelation (@Eq A) :=
  sorry

theorem symmetric_transitive {A : Type}
    (R : Relation A) :
  Symmetric R →
  Transitive R →
  (a b : A) →
  R a b →
  R a a :=
  sorry






end MyTest
