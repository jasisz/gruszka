-- Sources of tests/adv/{bad,good}_aux_ctor_return_*.ndjson: a container's
-- constructor whose return type has the container's parameter for an index
-- (`Eq.refl : a = a`), nested in the block at that parameter. Lean refuses
-- the blocks, so here they are axioms, with the recursors Lean would make
-- and (where they have any: not into Prop alone) their rules as definitions;
-- scripts/aux_ctor_return.py makes the inductive records from them.
set_option linter.all false
set_option autoImplicit false

namespace False_
/-- `A = B`; the second constructor is there for Lean to refuse the block
for its return type, not for a K-like container -/
inductive Is (A : Prop) : Prop → Prop | refl : Is A A | absurd (B : Prop) (h : False) : Is A B
-- inductive T : Prop | mk (X : Prop) (e : Is T X) (f : X → False) : T
axiom T : Prop
axiom T.mk : (X : Prop) → Is T X → (X → False) → T
axiom T.rec : (m : T → Prop) → (m1 : (X : Prop) → Is T X → Prop) →
  (mk : (X : Prop) → (e : Is T X) → (f : X → False) → m1 X e → m (T.mk X e f)) → (refl : m1 T Is.refl) → (absurd : (B : Prop) → (h : False) → m1 B (Is.absurd B h)) →
  (t : T) → m t
axiom T.rec_1 : (m : T → Prop) → (m1 : (X : Prop) → Is T X → Prop) →
  (mk : (X : Prop) → (e : Is T X) → (f : X → False) → m1 X e → m (T.mk X e f)) → (refl : m1 T Is.refl) → (absurd : (B : Prop) → (h : False) → m1 B (Is.absurd B h)) →
  (X : Prop) → (e : Is T X) → m1 X e
theorem no : T → False := fun t =>
  T.rec (fun _ => False) (fun _ _ => True)
    (fun X e f _ => f (Is.rec (motive := fun X _ => X) t (fun B h => h.elim) e)) True.intro (fun _ _ => True.intro) t
/-- no axiom but the block itself -/
theorem bad : False := no (T.mk T Is.refl no)
end False_

namespace Type_
universe u
/-- a container of types, its constructor's index is the parameter -/
inductive Fam (A : Type) : Type → Type | mk : Fam A A
-- inductive T : Type | leaf | node (t : Fam T Nat) : T
axiom T : Type
axiom T.leaf : T
axiom T.node : Fam T Nat → T
axiom T.rec : (m : T → Sort u) → (m1 : (X : Type) → Fam T X → Sort u) →
  (leaf : m T.leaf) → (node : (t : Fam T Nat) → m1 Nat t → m (T.node t)) → (mk : m1 T Fam.mk) → (t : T) → m t
axiom T.rec_1 : (m : T → Sort u) → (m1 : (X : Type) → Fam T X → Sort u) →
  (leaf : m T.leaf) → (node : (t : Fam T Nat) → m1 Nat t → m (T.node t)) → (mk : m1 T Fam.mk) →
  (X : Type) → (t : Fam T X) → m1 X t
noncomputable def rule_leaf := fun (m : T → Sort u) (m1 : (X : Type) → Fam T X → Sort u)
  (leaf : m T.leaf) (node : (t : Fam T Nat) → m1 Nat t → m (T.node t)) (mk : m1 T Fam.mk) => leaf
noncomputable def rule_node := fun (m : T → Sort u) (m1 : (X : Type) → Fam T X → Sort u)
  (leaf : m T.leaf) (node : (t : Fam T Nat) → m1 Nat t → m (T.node t)) (mk : m1 T Fam.mk)
  (t : Fam T Nat) => node t (T.rec_1 m m1 leaf node mk Nat t)
noncomputable def rule_mk := fun (m : T → Sort u) (m1 : (X : Type) → Fam T X → Sort u)
  (leaf : m T.leaf) (node : (t : Fam T Nat) → m1 Nat t → m (T.node t)) (mk : m1 T Fam.mk) => mk
end Type_

/-- what Lean takes: the constructor's index does not mention the parameter -/
inductive Tag (A : Type) : Type → Type | mk (a : A) : Tag A Nat
inductive T | leaf | node (t : Tag T Nat) : T
