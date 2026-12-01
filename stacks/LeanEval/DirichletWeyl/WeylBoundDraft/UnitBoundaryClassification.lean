module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.UnitBoundaryClassification

open Complex

variable {q : ℕ}

/-- Diagonal covariance normalizes any unit second coordinate. -/
theorem second_unit (K : ZMod q → ZMod q → ℂ) (κ : DirichletCharacter ℂ q)
    (hD : ∀ (u : (ZMod q)ˣ) (c d : ZMod q),
      K ((u⁻¹ : (ZMod q)ˣ) * c) ((u : ZMod q) * d) = K c d * κ (u : ZMod q))
    (c : ZMod q) (u : (ZMod q)ˣ) :
    K c (u : ZMod q) = κ (u : ZMod q) * K ((u : ZMod q) * c) 1 := by
  calc
    K c (u : ZMod q) = K ((u : ZMod q) * c) 1 * κ (u : ZMod q) := by
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using
        hD u ((u : ZMod q) * c) 1
    _ = _ := mul_comm _ _

/-- The unit first-coordinate branch is uniform in the level, including prime squares. -/
theorem first_unit (K : ZMod q → ZMod q → ℂ) (κ : DirichletCharacter ℂ q)
    (hU : ∀ (c d b : ZMod q), K c (c * b + d) = K c d)
    (hD : ∀ (u : (ZMod q)ˣ) (c d : ZMod q),
      K ((u⁻¹ : (ZMod q)ˣ) * c) ((u : ZMod q) * d) = K c d * κ (u : ZMod q))
    (u : (ZMod q)ˣ) (d : ZMod q) :
    K (u : ZMod q) d = κ⁻¹ (u : ZMod q) * K 1 0 := by
  have hu : K (u : ZMod q) d = K (u : ZMod q) 0 := by
    simpa only [← mul_assoc, Units.mul_inv, one_mul, add_zero] using
      hU (u : ZMod q) 0 ((↑u⁻¹ : ZMod q) * d)
  have hd := hD u⁻¹ 1 0
  rw [hu, MulChar.inv_apply, Ring.inverse_unit]
  simpa only [inv_inv, mul_one, mul_zero, mul_comm] using hd

end DirichletWeylBound.UnitBoundaryClassification
