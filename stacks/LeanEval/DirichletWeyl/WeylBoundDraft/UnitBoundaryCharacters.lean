module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.UnitBoundaryCharacters

open Complex

variable {q : ℕ}

/-- Any nonzero scalar eigenspace supported on the two extreme Bruhat strata has one of the
actual two characters, for arbitrary modulus. -/
theorem character_eq (K : ZMod q → ZMod q → ℂ) (κ ψ : DirichletCharacter ℂ q)
    (hV : ∀ c d, K c d = if c = 0 then κ d * K 0 1 else κ⁻¹ c * K 1 0)
    (hD : ∀ (u : (ZMod q)ˣ) (c d : ZMod q),
      K ((u⁻¹ : (ZMod q)ˣ) * c) ((u : ZMod q) * d) = K c d * κ (u : ZMod q))
    (hS : ∀ (u : (ZMod q)ˣ) (c d : ZMod q),
      K ((u : ZMod q) * c) ((u : ZMod q) * d) = ψ (u : ZMod q) * K c d)
    (hne : ∃ c d, K c d ≠ 0) : ψ = κ ∨ ψ = κ⁻¹ := by
  classical
  by_cases h01 : K 0 1 = 0
  · right
    have h10 : K 1 0 ≠ 0 := by
      intro h10
      obtain ⟨c, d, hcd⟩ := hne
      apply hcd
      rw [hV, h01, h10]
      simp
    apply MulChar.ext
    intro u
    apply mul_right_cancel₀ h10
    have hs : K (u : ZMod q) 0 = ψ (u : ZMod q) * K 1 0 := by
      simpa only [mul_one, mul_zero] using hS u 1 0
    have hd : K (u : ZMod q) 0 = K 1 0 * κ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      simpa only [inv_inv, mul_one, mul_zero] using hD u⁻¹ 1 0
    rw [MulChar.inv_apply, Ring.inverse_unit]
    exact hs.symm.trans (hd.trans (mul_comm _ _))
  · left
    apply MulChar.ext
    intro u
    apply mul_right_cancel₀ h01
    have hs : K 0 (u : ZMod q) = ψ (u : ZMod q) * K 0 1 := by
      simpa only [mul_one, mul_zero] using hS u 0 1
    have hd : K 0 (u : ZMod q) = K 0 1 * κ (u : ZMod q) := by
      simpa only [mul_one, mul_zero] using hD u 0 1
    exact hs.symm.trans (hd.trans (mul_comm _ _))

end DirichletWeylBound.UnitBoundaryCharacters
