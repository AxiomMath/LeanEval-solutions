module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScatteringEulerFactors
open Complex

lemma totient_ratio (q : ℕ) (hq : q≠0) :
    (q.totient:ℝ)/(q:ℝ)=∏ p∈q.primeFactors, (1-(p:ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hq)).mpr (by rw [h]; ring)

lemma factor_lower {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : s.re=1) :
    0<1-(p:ℝ)⁻¹ ∧ 1-(p:ℝ)⁻¹≤‖1-(p:ℂ)^(-s)‖ := by
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hn : ‖(p:ℂ)^(-s)‖=(p:ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos,neg_re,hs,Real.rpow_neg_one]
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR),by simpa only [norm_one,hn] using norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))⟩

lemma product_bound (q : ℕ) (hq : q≠0) {s : ℂ} (hs : s.re=1) :
    (q.totient:ℝ)/(q:ℝ)*(∏ p∈q.primeFactors, ‖1-(p:ℂ)^(-s)‖⁻¹)≤1 := by
  rw [totient_ratio q hq,←Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro p hp
    exact mul_nonneg (factor_lower (Nat.prime_of_mem_primeFactors hp) hs).1.le (inv_nonneg.mpr (norm_nonneg _))
  · intro p hp
    obtain ⟨hpos,hbound⟩ := factor_lower (Nat.prime_of_mem_primeFactors hp) hs
    exact (mul_inv_le_iff₀ (hpos.trans_le hbound)).mpr (by simpa only [one_mul] using hbound)

end DirichletWeylBound.ScatteringEulerFactors
