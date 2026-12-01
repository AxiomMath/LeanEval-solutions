module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingConductorArithmetic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingCharacterPair

variable {q : ℕ}

/-- The two twists of a compatible inducing pair are exact inverses. -/
theorem inverse_pair (χ μ ν : DirichletCharacter ℂ q) (hpair : μ * ν = χ ^ 2) :
    χ * ν⁻¹ = (χ * μ⁻¹)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  calc
    (χ * ν⁻¹) * (χ * μ⁻¹) = χ ^ 2 * (μ * ν)⁻¹ := by
      simp only [pow_two, mul_inv_rev]
      ac_rfl
    _ = 1 := by rw [hpair, mul_inv_cancel]

/-- Primitive twisting survives every inducing pair whose conductor product
fits in the original level. -/
theorem twist_isPrimitive [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ * ν = χ ^ 2) (hlevel : μ.conductor * ν.conductor ∣ q) :
    (χ * μ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  apply Nat.dvd_antisymm (DirichletCharacter.conductor_dvd_level _)
  apply InducingConductorArithmetic.dvd_of_two_lcm (NeZero.ne q)
    (DirichletCharacter.conductor_ne_zero _) μ.conductor_ne_zero ν.conductor_ne_zero
    (a := μ.conductor) (b := ν.conductor)
  · have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * μ⁻¹) μ
    simpa only [mul_assoc, inv_mul_cancel, mul_one, (show χ.conductor = q from hχ)] using h
  · have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ν⁻¹) ν
    have he := inverse_pair χ μ ν hpair
    have hc : (χ * ν⁻¹) * ν = χ := by simp [mul_assoc]
    rw [hc, (show χ.conductor = q from hχ)] at h
    simpa only [he, DirichletCharacter.conductor_inv] using h
  · exact hlevel

end DirichletWeylBound.InducingCharacterPair
