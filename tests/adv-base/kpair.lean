-- Source of tests/adv/{good,bad}_kpair_*.ndjson: a race at the top of a
-- comparison, under a common regular head whose arguments differ in one
-- position, with a side that cannot step (it is stuck on a variable). M is
-- out at once, and the congruence strategy's round is the reference loop's
-- own next step (the arguments compared to the end before unfolding): the
-- race ends there and the reference goes on without a budget. The vectors
-- decide such pairs each way, with the stuck side on either hand and under
-- a definition of the file; with two pairs of arguments that differ the
-- race stays as before. The bad vectors are the same shapes with sides
-- that differ, at once or after the whole computation.
-- Built with Lean v4.36.0-rc1 (lean -o KPair.olean kpair.lean) and exported
-- one declaration per vector (lean4export KPair -- DECL).
--   good_kpair_stuck        goodPairStuck
--   good_kpair_stuck_swap   goodPairStuckSwap
--   bad_kpair_stuck         badPairStuck
--   bad_kpair_stuck_late    badPairStuckLate
--   bad_kpair_stuck_swap    badPairStuckSwap
--   good_kpair_def          goodPairDef
--   bad_kpair_def           badPairDef
--   good_kpair_two          goodPairTwo
import Lean
open Lean Meta Elab Tactic

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

/-- The element at a place of a list (0 past its end). -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

/-- Is `xs` the list `0, 1, .., n - 1` on its first `n` places? Quadratic. -/
def chk (xs : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => chk xs n && Nat.beq (nth xs n) n

/-- `acc` after `n - 1, .., 1, 0`: `up n []` is `0, 1, .., n - 1`. -/
def up : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => up n (n :: acc)

/-- A definition of the file with a regular hint. -/
def both (a b : Bool) : Bool := cond a b false

/-! One pair of arguments differs; one of the two is stuck on a variable,
the other comes to it after a whole computation -/

set_option debug.skipKernelTC true in
theorem goodPairStuck (p q : Nat) :
    (true && cond (chk (up 300 []) 300) (Nat.beq p q) false) = (true && Nat.beq p q) := by
  unchecked_rfl

set_option debug.skipKernelTC true in
theorem goodPairStuckSwap (p q : Nat) :
    (true && Nat.beq p q) = (true && cond (chk (up 300 []) 300) (Nat.beq p q) false) := by
  unchecked_rfl

/-! The same with sides that differ: another stuck term, or (after the
whole computation) the other branch -/

set_option debug.skipKernelTC true in
theorem badPairStuck (p q : Nat) :
    (true && cond (chk (up 300 []) 300) (Nat.beq q p) false) = (true && Nat.beq p q) := by
  unchecked_rfl

set_option debug.skipKernelTC true in
theorem badPairStuckLate (p q : Nat) :
    (true && cond (chk (up 299 [] ++ [7]) 300) (Nat.beq p q) false) = (true && Nat.beq p q) := by
  unchecked_rfl

set_option debug.skipKernelTC true in
theorem badPairStuckSwap (p q : Nat) :
    (true && Nat.beq p q) = (true && cond (chk (up 300 []) 300) (Nat.beq q p) false) := by
  unchecked_rfl

/-! Under a definition of the file, the first argument the one that differs -/

set_option debug.skipKernelTC true in
theorem goodPairDef (p q : Nat) :
    both (cond (chk (up 300 []) 300) (Nat.beq p q) false) true = both (Nat.beq p q) true := by
  unchecked_rfl

set_option debug.skipKernelTC true in
theorem badPairDef (p q : Nat) :
    both (cond (chk (up 300 []) 300) (Nat.beq q p) false) true = both (Nat.beq p q) true := by
  unchecked_rfl

/-! Two pairs of arguments differ: the congruence strategy's order is not
the reference's, the race as before -/

set_option debug.skipKernelTC true in
theorem goodPairTwo (p q : Nat) :
    (cond true true false && cond (chk (up 300 []) 300) (Nat.beq p q) false) = (true && Nat.beq p q) := by
  unchecked_rfl
