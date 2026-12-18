-- Source of tests/adv/{good,bad}_mstep_*.ndjson: strategy M past operands
-- that do not meet. Two closed Nat operations whose operands are not
-- literals wait for each other; when the operands do not meet either, M
-- goes on: by the operation's own definition (several operands differ, or
-- the other side has no definition to step by) or, under a common head with
-- one operand that differs, on that operand (congruence). The bad vectors
-- are the same shapes one off: every step M takes is a reduction, so a
-- meeting must not appear where the sides differ.
-- Built with Lean v4.36.0-rc1 (lean -o MStep.olean mstep.lean) and exported
-- one declaration per vector (lean4export MStep -- DECL).
--   good_mstep_sum       goodStepSum
--   bad_mstep_sum        badStepSum
--   good_mstep_swap      goodStepSwap
--   good_mstep_inner     goodStepInner
--   bad_mstep_inner      badStepInner
--   good_mstep_mul       goodStepMul
--   bad_mstep_mul        badStepMul
--   good_mstep_sub       goodStepSub
--   bad_mstep_sub        badStepSub
import Lean
open Lean Meta Elab Tactic

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

/-- A closed number that takes the kernel some thousands of steps. -/
def work (n : Nat) : Nat := (List.range n).foldl (fun a b => (a + b * b) % 1000003) 7

/-! Both operands differ: `(x + 1) + 1` against `x + 2` meet after a step of
`Nat.add`'s own recursion on each side (Arena's
unfold-before-literal-fallback) -/

set_option debug.skipKernelTC true in
theorem goodStepSum : [work 400 + 1, 1].sum = work 400 + (2 + 0) := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem badStepSum : [work 400 + 1, 1].sum = work 400 + (3 + 0) := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem goodStepSwap : work 400 + (2 + 0) = [work 400 + 1, 1].sum := by unchecked_rfl

/-! One operand differs and is not decided under the allowance: the sides
are that operand's -/

set_option debug.skipKernelTC true in
theorem goodStepInner : [2, work 400 + 1, 1].sum = 2 + (work 400 + (2 + 0)) := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem badStepInner : [2, work 400 + 1, 1].sum = 2 + (work 400 + (1 + 0)) := by unchecked_rfl

/-! Another operation: `Nat.mul`'s recursion gives sums, whose operands are
compared in turn -/

set_option debug.skipKernelTC true in
theorem goodStepMul : (work 400 * 2) * (1 + 1) = work 400 * (2 * 2) := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem badStepMul : (work 400 * 2) * (1 + 1) = work 400 * (2 * 2 + 1) := by unchecked_rfl

/-! Truncated subtraction: a step of the definition is a predecessor, not
a successor to strip -/

set_option debug.skipKernelTC true in
theorem goodStepSub : (work 400 - 1) - (1 + 0) = work 400 - (2 + 0) := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem badStepSub : (work 400 + 1) - (1 + 0) = work 400 - (1 + 0) := by unchecked_rfl
