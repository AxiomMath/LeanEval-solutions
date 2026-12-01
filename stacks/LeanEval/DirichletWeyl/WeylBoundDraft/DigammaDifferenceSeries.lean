module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaEulerLogDerivative
public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma summable_norm_digamma_term {z u : ℂ} (hz : 0 < z.re) (hzu : 0 < (z+u).re) :
    Summable (fun m : ℕ => ‖u / ((z+m)*(z+u+m))‖) := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable (fun m : ℕ => ‖u‖ * (1 / ((m+1 : ℕ) : ℝ)^2)) := by
    exact ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      (add_left_injective 1)).mul_left ‖u‖
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro m
  rw [norm_div, norm_mul, mul_one_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _)
  · positivity
  · have h1 : ((m+1 : ℕ) : ℝ) ≤ ‖z + (m+1 : ℕ)‖ := by
      have h := re_le_norm (z + (m+1 : ℕ))
      simp only [add_re, natCast_re] at h
      linarith
    have h2 : ((m+1 : ℕ) : ℝ) ≤ ‖z+u + (m+1 : ℕ)‖ := by
      have h := re_le_norm (z+u + (m+1 : ℕ))
      simp only [add_re, natCast_re] at h
      simp only [add_re] at hzu
      linarith
    simpa only [pow_two] using mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

lemma hasSum_digamma_difference {z u : ℂ} (hz : 0 < z.re) (hzu : 0 < (z+u).re) :
    HasSum (fun m : ℕ => u / ((z+m)*(z+u+m))) (digamma (z+u) - digamma z) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_digamma_term hz hzu)).mpr
  exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_digamma_difference hz hzu)

/-- The actual Gamma logarithmic derivative has the absolutely convergent difference series. -/
lemma digamma_difference_tsum {z u : ℂ} (hz : 0 < z.re) (hzu : 0 < (z+u).re) :
    digamma (z+u) - digamma z = ∑' m : ℕ, u / ((z+m)*(z+u+m)) :=
  (hasSum_digamma_difference hz hzu).tsum_eq.symm

end DirichletWeylBound.GammaEulerMellin
