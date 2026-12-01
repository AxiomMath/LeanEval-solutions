module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

/-- Continuous, compactly truncated Euler approximation to the exponential. -/
def cutoff (N : ℕ) (x : ℝ) : ℝ := max (1 - x / N) 0 ^ N

lemma continuous_cutoff (N : ℕ) : Continuous (cutoff N) := by
  unfold cutoff
  fun_prop

lemma cutoff_eq_of_le {N : ℕ} {x : ℝ} (hx : x ≤ N) :
    cutoff N x = (1 - x / N) ^ N := by
  unfold cutoff
  rw [max_eq_left (sub_nonneg.mpr (div_le_one_of_le₀ hx (Nat.cast_nonneg N)))]

lemma cutoff_eq_zero {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : (N : ℝ) ≤ x) :
    cutoff N x = 0 := by
  unfold cutoff
  rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr (by simpa using hx)))]
  exact zero_pow hN

lemma cutoff_nonneg (N : ℕ) (x : ℝ) : 0 ≤ cutoff N x :=
  pow_nonneg (le_max_right _ _) _

lemma cutoff_le_exp_neg {N : ℕ} (hN : N ≠ 0) {x : ℝ} (_hx : 0 < x) :
    cutoff N x ≤ Real.exp (-x) := by
  by_cases h : x ≤ N
  · rw [cutoff_eq_of_le h]
    exact Real.one_sub_div_pow_le_exp_neg h
  · rw [cutoff_eq_zero hN (le_of_not_ge h)]
    exact (Real.exp_pos _).le

lemma tendsto_cutoff (x : ℝ) :
    Tendsto (fun N : ℕ => cutoff N x) atTop (𝓝 (Real.exp (-x))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-x)
  apply h.congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with N hN
  rw [Nat.ceil_le] at hN
  rw [cutoff_eq_of_le hN, neg_div, ← sub_eq_add_neg]

lemma cutoff_isBigO_top (N : ℕ) (hN : N ≠ 0) (a : ℝ) :
    (fun x => (cutoff N x : ℂ)) =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
  simp [cutoff_eq_zero hN hx]

lemma cutoff_isBigO_zero (N : ℕ) :
    (fun x => (cutoff N x : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0:ℝ))) := by
  simp_rw [neg_zero, Real.rpow_zero]
  apply isBigO_const_of_tendsto (y := (1 : ℂ)) _ one_ne_zero
  have h : Continuous (fun x => (cutoff N x : ℂ)) := continuous_ofReal.comp (continuous_cutoff N)
  have hlim : Tendsto (fun x => (cutoff N x : ℂ)) (𝓝[>] 0) (𝓝 (cutoff N 0 : ℂ)) := h.continuousWithinAt
  simpa [cutoff, max_eq_left zero_le_one] using hlim

lemma mellin_cutoff_hasDerivAt {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun x => Real.log x • (cutoff N x : ℂ)) z ∧
    HasDerivAt (mellin (fun x => (cutoff N x : ℂ)))
      (mellin (fun x => Real.log x • (cutoff N x : ℂ)) z) z := by
  apply mellin_hasDerivAt_of_isBigO_rpow
    ((continuous_ofReal.comp (continuous_cutoff N)).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (cutoff_isBigO_top N hN (z.re + 1)) (lt_add_one _) (cutoff_isBigO_zero N) hz

lemma mellin_cutoff_eq_GammaSeq {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x => (cutoff N x : ℂ)) z = GammaSeq z N := by
  rw [GammaSeq_eq_approx_Gamma_integral hz hN, mellin,
    intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  have heq : (fun x : ℝ => (x : ℂ) ^ (z - 1) • (cutoff N x : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 (N : ℝ)).indicator (fun x : ℝ => ((1 - x / N) ^ N : ℝ) * (x : ℂ) ^ (z - 1)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with x hx
    by_cases h : x ≤ N
    · rw [indicator_of_mem (show x ∈ Ioc 0 (N : ℝ) from ⟨hx, h⟩), cutoff_eq_of_le h, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem (show x ∉ Ioc 0 (N : ℝ) from fun h' => h h'.2), cutoff_eq_zero hN (le_of_not_ge h)]
      simp
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

lemma gammaSeq_hasDerivAt {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun z => GammaSeq z N)
      (mellin (fun x => Real.log x • (cutoff N x : ℂ)) z) z := by
  apply (mellin_cutoff_hasDerivAt hN hz).2.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  exact (mellin_cutoff_eq_GammaSeq hN hw).symm

end DirichletWeylBound.GammaEulerMellin
