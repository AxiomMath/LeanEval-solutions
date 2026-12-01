module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DigammaDifferenceSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma hasDerivAt_inverse_nat_power (k m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ((w+m)^k)⁻¹)
      (-(k : ℂ)*((z+m)^(k+1))⁻¹) z := by
  have h := (hasDerivAt_zpow (-(k : ℤ)) (z+m) (Or.inl (add_nat_ne_zero hz m))).comp z
    ((hasDerivAt_id z).add_const (m : ℂ))
  simpa only [show -(k : ℤ)-1 = -((k+1 : ℕ) : ℤ) by omega,
    Function.comp_def, id_eq, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, mul_one] using h

lemma norm_inverse_power_tail_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    ‖((z+(m+1 : ℕ))^k)⁻¹‖ ≤ 1 / ((m+1 : ℕ) : ℝ)^2 := by
  have hm : (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  have hnorm : ((m+1 : ℕ) : ℝ) ≤ ‖z+(m+1 : ℕ)‖ := by
    have h := re_le_norm (z+(m+1 : ℕ))
    simp only [add_re, natCast_re] at h
    linarith
  rw [norm_inv, norm_pow, one_div]
  apply (inv_le_inv₀ (pow_pos (lt_of_lt_of_le zero_lt_one (hm.trans hnorm)) _) (by positivity)).mpr
  exact (pow_le_pow_left₀ (by positivity) hnorm 2).trans
    (pow_le_pow_right₀ (hm.trans hnorm) hk)

lemma summable_inverse_power {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun m : ℕ => ((z+m)^k)⁻¹) := by
  rw [← summable_nat_add_iff 1]
  apply Summable.of_norm_bounded
    (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).comp_injective (add_left_injective 1)))
  exact norm_inverse_power_tail_le hk hz

lemma hasDerivAt_inverse_power_tail {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∑' m : ℕ, ((w+(m+1 : ℕ))^k)⁻¹)
      (-(k : ℂ)*(∑' m : ℕ, ((z+(m+1 : ℕ))^(k+1))⁻¹)) z := by
  have hs : Summable (fun m : ℕ => (k : ℝ)*(1/((m+1 : ℕ) : ℝ)^2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).comp_injective (add_left_injective 1)).mul_left _
  have h := hasDerivAt_tsum_of_isPreconnected hs (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_re_gt 0).isPreconnected
    (fun m w hw => hasDerivAt_inverse_nat_power k (m+1) hw)
    (fun m w hw => ?_) hz ((summable_inverse_power hk hz).comp_injective (add_left_injective 1)) hz
  · simpa only [tsum_mul_left] using h
  · simp only [norm_mul, norm_neg, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_inverse_power_tail_le (by omega) hw m) (Nat.cast_nonneg k)

lemma hasDerivAt_inverse_power_sum {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∑' m : ℕ, ((w+m)^k)⁻¹)
      (-(k : ℂ)*(∑' m : ℕ, ((z+m)^(k+1))⁻¹)) z := by
  have h0 := hasDerivAt_inverse_nat_power k 0 hz
  simp only [Nat.cast_zero, add_zero] at h0
  have h := h0.add (hasDerivAt_inverse_power_tail hk hz)
  have hs := (summable_inverse_power (by omega : 2 ≤ k+1) hz).tsum_eq_zero_add
  simp only [Nat.cast_zero, add_zero] at hs
  rw [← mul_add, ← hs] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  simpa using (summable_inverse_power hk hw).tsum_eq_zero_add

end DirichletWeylBound.GammaEulerMellin
