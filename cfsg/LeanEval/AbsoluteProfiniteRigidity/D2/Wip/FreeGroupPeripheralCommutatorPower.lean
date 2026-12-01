module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupCyclicRotation
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupTurnDefect
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.IntegerRotationDefect
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterPeripheralConjugacy

@[expose] public section

/-! The boundary commutator of a rank-two free group is not a nontrivial
proper power of any single commutator, even up to conjugation. -/
namespace Submission.FreeGroupPeripheralCommutatorPower

open Submission.FreeGroupTurnScore
open Submission.FreeGroupCyclicRotation
open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy

theorem rotation_square (x : FibreGroup) : rotation (x ^ 2) = 2 * rotation x := by
  simpa using rotation_pow x 2

theorem rotation_conjugate (g x : FibreGroup) :
    rotation (g * x * g⁻¹) = rotation x :=
  IntegerRotationDefect.conjugacy_invariant openTurn rotation openTurn_mul_defect
    openTurn_inv openTurn_close rotation_square g x

theorem rotation_inv (x : FibreGroup) : rotation x⁻¹ = -rotation x :=
  IntegerRotationDefect.inverse_neg openTurn rotation openTurn_inv
    openTurn_close rotation_square x

theorem rotation_mul_defect (x y : FibreGroup) :
    |rotation (x * y) - rotation x - rotation y| ≤ 1 :=
  IntegerRotationDefect.defect_le_one openTurn rotation openTurn_mul_defect
    openTurn_close rotation_square rotation_conjugate x y

theorem rotation_commutator (x y : FibreGroup) :
    |rotation (x * y * x⁻¹ * y⁻¹)| ≤ 1 :=
  IntegerRotationDefect.commutator_le_one rotation rotation_mul_defect
    rotation_conjugate rotation_inv x y

@[simp] theorem rotation_peripheral : rotation peripheral = 1 := by
  have hw : peripheral.toWord = [(0, true), (1, true), (0, false), (1, false)] := rfl
  unfold rotation
  rw [hw]
  decide +kernel

theorem rotation_peripheral_zpow (n : ℤ) : rotation (peripheral ^ n) = n := by
  cases n with
  | ofNat n => simp [rotation_pow]
  | negSucc n =>
    simp only [zpow_negSucc, rotation_inv, rotation_pow, rotation_peripheral, mul_one]
    omega

/-- Exact integral exponent obstruction for the peripheral commutator. -/
theorem exponent_eq_zero_or_one_or_neg_one (x y g : FibreGroup) (n : ℤ)
    (h : x * y * x⁻¹ * y⁻¹ = g * peripheral ^ n * g⁻¹) :
    n = 0 ∨ n = 1 ∨ n = -1 :=
  IntegerRotationDefect.exponent_eq_zero_or_one_or_neg_one rotation peripheral
    rotation_commutator rotation_conjugate rotation_peripheral_zpow x y g n h

/-- For a noncommuting pair, the exponent must be a unit. -/
theorem exponent_eq_one_or_neg_one (x y g : FibreGroup) (n : ℤ)
    (hxy : x * y ≠ y * x)
    (h : x * y * x⁻¹ * y⁻¹ = g * peripheral ^ n * g⁻¹) :
    n = 1 ∨ n = -1 := by
  rcases exponent_eq_zero_or_one_or_neg_one x y g n h with hz | hunit
  · subst n
    have hc : x * y * x⁻¹ * y⁻¹ = 1 := by simpa using h
    apply False.elim
    apply hxy
    have hh := congrArg (fun z => z * y * x) hc
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using hh
  · exact hunit

end Submission.FreeGroupPeripheralCommutatorPower
