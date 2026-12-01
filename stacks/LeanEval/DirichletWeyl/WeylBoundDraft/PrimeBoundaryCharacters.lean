module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeBoundaryClassification

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimeBoundaryCharacters

open Complex

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero prime-level scalar eigenspace has one of the two actual inducing ratios. -/
theorem character_eq (K : ZMod p → ZMod p → ℂ) (κ ψ : DirichletCharacter ℂ p)
    (hU : ∀ (c d b : ZMod p), K c (c * b + d) = K c d)
    (hD : ∀ (u : (ZMod p)ˣ) (c d : ZMod p),
      K ((u⁻¹ : (ZMod p)ˣ) * c) ((u : ZMod p) * d) = K c d * κ (u : ZMod p))
    (h0 : K 0 0 = 0)
    (hS : ∀ (u : (ZMod p)ˣ) (c d : ZMod p),
      K ((u : ZMod p) * c) ((u : ZMod p) * d) = ψ (u : ZMod p) * K c d)
    (hne : ∃ c d, K c d ≠ 0) : ψ = κ ∨ ψ = κ⁻¹ := by
  classical
  have ext_units (a b : DirichletCharacter ℂ p)
      (h : ∀ u : (ZMod p)ˣ, a (u : ZMod p) = b (u : ZMod p)) : a = b := by
    exact MulChar.ext h
  by_cases h01 : K 0 1 = 0
  · right
    have h10 : K 1 0 ≠ 0 := by
      intro h10
      obtain ⟨c, d, hcd⟩ := hne
      apply hcd
      rw [PrimeBoundaryClassification.value K κ hU hD h0, h01, h10]
      simp
    apply ext_units
    intro u
    apply mul_right_cancel₀ h10
    have hs : K (u : ZMod p) 0 = ψ (u : ZMod p) * K 1 0 := by
      simpa only [mul_one, mul_zero] using hS u 1 0
    have hd : K (u : ZMod p) 0 = K 1 0 * κ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      simpa only [inv_inv, mul_one, mul_zero] using hD u⁻¹ 1 0
    rw [MulChar.inv_apply, Ring.inverse_unit]
    exact hs.symm.trans (hd.trans (mul_comm _ _))
  · left
    apply ext_units
    intro u
    apply mul_right_cancel₀ h01
    have hs : K 0 (u : ZMod p) = ψ (u : ZMod p) * K 0 1 := by
      simpa only [mul_one, mul_zero] using hS u 0 1
    have hd : K 0 (u : ZMod p) = K 0 1 * κ (u : ZMod p) := by
      simpa only [mul_one, mul_zero] using hD u 0 1
    exact hs.symm.trans (hd.trans (mul_comm _ _))

end DirichletWeylBound.PrimeBoundaryCharacters
