module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InverseScaleSaving

/-- Arbitrarily many powers of the true large scale absorb a fixed conductor-width
polynomial; the chosen natural order depends only on the requested saving and theta. -/
theorem exists_order (θ E : ℝ) (hθ : 0<θ) : ∃N : ℕ,
    ∀Q U q Δ : ℝ,1≤Q → 0≤q → q≤Q → 0≤Δ → Δ≤Q → Q^θ≤U →
      q*Δ^5/U^N≤Q^(-E) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((E+6)/θ)
  refine ⟨N,?_⟩
  intro Q U q Δ hQ hq hqQ hΔ hΔQ hU
  have hQ0 : 0<Q := by linarith
  have hU0 : 0<U := (Real.rpow_pos_of_pos hQ0 θ).trans_le hU
  have hExp : E+6≤θ*(N:ℝ) := by
    have hh := (div_lt_iff₀ hθ).mp hN
    linarith
  have hden : Q^(E+6)≤U^N := calc
    _ ≤ Q^(θ*(N:ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ hExp
    _ = (Q^θ)^N := by rw [Real.rpow_mul hQ0.le,Real.rpow_natCast]
    _ ≤ U^N := pow_le_pow_left₀ (Real.rpow_nonneg hQ0.le θ) hU N
  have hnum : q*Δ^5≤Q^6 := by
    calc
      _ ≤ Q*Q^5 := mul_le_mul hqQ (pow_le_pow_left₀ hΔ hΔQ 5) (by positivity) hQ0.le
      _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hU0 N)).mpr
  calc
    _ ≤ Q^6 := hnum
    _ = Q^(-E)*Q^(E+6) := by rw [←Real.rpow_add hQ0];norm_num
    _ ≤ Q^(-E)*U^N := mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hQ0.le _)

end DirichletWeylBound.InverseScaleSaving
