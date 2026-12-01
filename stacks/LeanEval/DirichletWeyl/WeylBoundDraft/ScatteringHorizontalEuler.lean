module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringEulerFactors

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScatteringHorizontalEuler
open Complex Real

lemma factor_lower {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) :
    0 < 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc
      _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hpR.le (by linarith)
      _ = _ := Real.rpow_neg_one _
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR), by
    have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at h
    linarith⟩

lemma product_bound (q : ℕ) (hq : q ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    (q.totient : ℝ) / (q : ℝ) *
      (∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) ≤ 1 := by
  rw [ScatteringEulerFactors.totient_ratio q hq, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro p hp
    exact mul_nonneg (factor_lower (Nat.prime_of_mem_primeFactors hp) hs).1.le
      (inv_nonneg.mpr (norm_nonneg _))
  · intro p hp
    obtain ⟨hpos, hb⟩ := factor_lower (Nat.prime_of_mem_primeFactors hp) hs
    exact (mul_inv_le_iff₀ (hpos.trans_le hb)).mpr (by simpa using hb)

/-- The level factor only contracts for Re(s)≥1, including all even and nonsquarefree levels. -/
lemma norm_level_factor_le (q : ℕ) (hq : q ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(q.totient : ℂ) / (q : ℂ) ^ s /
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)))‖ ≤ 1 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hpow : (q : ℝ) ≤ (q : ℝ) ^ s.re := by
    simpa using Real.rpow_le_rpow_of_exponent_le hqR hs
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hq0,
    norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  calc
    _ ≤ (q.totient : ℝ) / (q : ℝ) *
        (∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) := by gcongr
    _ ≤ 1 := product_bound q hq hs

end DirichletWeylBound.ScatteringHorizontalEuler
