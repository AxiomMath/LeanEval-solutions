module

public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CuspCellSeries

/-- Primitive positive c-cell label and two fixed cusp-width residues. -/
abbrev Index (wL wR : ℕ+) := Σ c : ℕ+, (ZMod c)ˣ × ZMod wL × ZMod wR

lemma summable_weight (wL wR : ℕ+) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun v : Index wL wR => (v.1:ℝ)^(-(2*σ))) := by
  apply (summable_sigma_of_nonneg (fun v => Real.rpow_nonneg (by positivity) _)).mpr
  constructor
  · intro c
    exact Summable.of_finite
  · have hs : Summable (fun c : ℕ+ => (c:ℝ)^(1-2*σ)) :=
      summable_pnat_iff_summable_nat.mpr (Real.summable_nat_rpow.mpr (by linarith))
    apply (hs.mul_left ((wL:ℝ)*(wR:ℝ))).of_nonneg_of_le
    · intro c
      exact tsum_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
    · intro c
      rw [tsum_fintype]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        ZMod.card_units_eq_totient,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
      have hc : 0 < (c:ℝ) := by exact_mod_cast c.property
      rw [Real.rpow_sub hc,Real.rpow_one,div_eq_mul_inv,←Real.rpow_neg hc.le]
      have ht : (Nat.totient (c:ℕ):ℝ) ≤ (c:ℝ) := by exact_mod_cast Nat.totient_le (c:ℕ)
      calc
        _ ≤ (c:ℝ)*((wL:ℝ)*(wR:ℝ))*(c:ℝ)^(-(2*σ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
        _ = _ := by ring

end DirichletWeylBound.CuspCellSeries
