-- Source of tests/adv/{good,bad}_rule_eta_major{,_no_whnf}.ndjson: a derived
-- rule split on a structure's recursor meets a major that is no constructor
-- application. Every definition here is two calls deep and called often
-- enough to have its rule derived. With Lean 4.38:
--   lean -o rule_eta_major.olean rule_eta_major.lean
--   LEAN_PATH=.:$(lean --print-libdir) leanexport rule_eta_major -- NAME
import Lean
open Lean Meta Elab Tactic

set_option linter.all false
set_option debug.skipKernelTC true

/-- Closes a conjunction of equalities with `Eq.refl` of the left-hand
sides, unchecked. -/
partial def reflAll (t : Expr) : MetaM Expr := do
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!; let b := t.appArg!
    return mkApp4 (.const ``And.intro []) a b (← reflAll a) (← reflAll b)
  let some (_, l, _) := t.eq? | throwError "not an equality"
  mkEqRefl l
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun t _ => do reflAll (← instantiateMVars t))

/-! The fields of the major. `wrap b a` holds them in the other order than its
arguments, and `imp` is no symmetric function of them: a guard that took the
call's arguments for the fields, or the fields reversed, finds `x -> true`,
which is true at the first call and stays so. -/

structure Pair where (flag : Bool) (item : Bool)
/-- flag -> item -/
noncomputable def imp (p : Pair) : Bool :=
  Pair.rec (motive := fun _ => Bool) (fun a b => Bool.rec (motive := fun _ => Bool) true b a) p
noncomputable def choose (p : Pair) : Bool := imp p
def wrap (b a : Bool) : Pair := ⟨a, b⟩
/-- true -> b, that is b -/
noncomputable def r1 (b : Bool) : Bool := choose (wrap b true)
noncomputable def r8 (b : Bool) : Bool := r1 (r1 (r1 (r1 (r1 (r1 (r1 (r1 b)))))))

/-- `b`, by a recursor: its major is brought to a constructor, where
comparing the calls themselves would unfold them side by side -/
noncomputable def same (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false true b

theorem good_rule_eta_major : same (r1 (r8 (r8 (r8 (r8 (r8 false)))))) = false := by unchecked_rfl
theorem bad_rule_eta_major : same (r1 (r8 (r8 (r8 (r8 (r8 false)))))) = true := by unchecked_rfl

/-! The last major has no weak head normal form (Coquand's `Omega`): the
guard must not ask for it. -/

theorem tautext {A B : Prop} (a : A) (b : B) : A = B := propext ⟨fun _ => b, fun _ => a⟩
def True' : Prop := ∀ A : Prop, A → A
def delta : True' → True' := fun z => z (True' → True') id z
def omega : True' := fun _ a => cast (tautext id a) delta
def Omega : True' := delta omega

noncomputable def both (n : Nat) (h : True ∧ True) : Nat :=
  And.rec (motive := fun _ => Nat) (fun _ _ => Nat.succ n) h
noncomputable def both2 (n : Nat) (h : True ∧ True) : Nat := both n h
noncomputable def pred (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) n

/-- 40 equalities to have the rule derived, then `p` -/
elab "after_calls% " p:term : term => do
  let mut p ← Term.elabType p
  for i in [0:40] do
    let n := mkNatLit i
    let call := mkApp2 (.const ``both2 []) n (mkApp4 (.const ``And.intro []) (.const ``True []) (.const ``True []) (.const ``True.intro []) (.const ``True.intro []))
    p := mkApp2 (.const ``And []) (← mkEq (.app (.const ``pred []) call) n) p
  return p

theorem good_rule_eta_major_no_whnf :
    after_calls% (pred (both2 1 (Omega _ (⟨.intro, .intro⟩ : True ∧ True))) = 1) := by unchecked_rfl
theorem bad_rule_eta_major_no_whnf :
    after_calls% (pred (both2 1 (Omega _ (⟨.intro, .intro⟩ : True ∧ True))) = 2) := by unchecked_rfl
