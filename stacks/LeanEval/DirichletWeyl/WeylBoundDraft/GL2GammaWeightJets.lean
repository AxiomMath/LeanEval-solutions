module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaPositiveIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2SpectralIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex MeasureTheory Set Filter
open scoped ContDiff

/-- The actual normalized mixed y/spectral derivative on a positive Mellin line. -/
lemma mixedJet_eq_positive_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k n : ℕ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (t : ℝ) :
    (y : ℂ)^k * iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t =
      (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t := by
  have he : (fun u : ℝ => (y : ℂ)^k * iteratedDeriv k (GL2AFEWeight.weight χ j u) y) =
      fun u : ℝ => (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ,
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v) := by
    funext u
    exact GL2AFEWeightFullDerivative.normalized_iteratedDeriv_eq_positive_line χ j hj k u hy hc
  rw [← iteratedDeriv_const_mul_field,he,iteratedDeriv_const_mul_field,
    GL2LargeMellinTail.iteratedDeriv_integral_eq χ j hj k n (by linarith) hc.ne' hy t]

/-- At positive total derivative order the sole Mellin residue disappears. -/
lemma mixedJet_eq_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k n : ℕ) (hkn : 1 ≤ n ∨ 1 ≤ k)
    {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hy : 0 < y) (t : ℝ) :
    (y : ℂ)^k * iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t =
      (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (-δ) v)) t := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · have hn : 0 < n := by omega
    have he : (fun u : ℝ => GL2AFEWeight.weight χ j u y) = fun u : ℝ =>
        1 + (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ,
          GL2AFEWeightFullDerivative.scaledIntegrand χ j 0 u y (AFEWeight.line (-δ) v) := by
      funext u
      have h := GL2AFEWeightResidue.weight_sub_one_eq_negative_line χ j hj u hy hδ hδ'
      simp only [GL2AFEWeightFullDerivative.scaledIntegrand,GL2AFEWeightDerivative.multiplier_zero,one_mul]
      exact eq_add_of_sub_eq' h
    simp only [pow_zero,one_mul,iteratedDeriv_zero]
    rw [he,iteratedDeriv_const_add hn,iteratedDeriv_const_mul_field,
      GL2LargeMellinTail.iteratedDeriv_integral_eq χ j hj 0 n (by linarith) (neg_ne_zero.mpr hδ.ne') hy t]
  · have he : (fun u : ℝ => (y : ℂ)^k * iteratedDeriv k (GL2AFEWeight.weight χ j u) y) =
        fun u : ℝ => (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ,
          GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (-δ) v) := by
      funext u
      exact GL2AFEWeightFullDerivative.normalized_iteratedDeriv_eq_negative_line χ j hj k hk u hy hδ hδ'
    rw [← iteratedDeriv_const_mul_field,he,iteratedDeriv_const_mul_field,
      GL2LargeMellinTail.iteratedDeriv_integral_eq χ j hj k n (by linarith) (neg_ne_zero.mpr hδ.ne') hy t]

/-- Actual spectral smoothness for every normalized y jet. -/
lemma contDiff_mixed_weight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) := by
  have he : (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) =
      fun u : ℝ => ((y : ℂ)^k)⁻¹ * ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ,
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line 2 v)) := by
    funext u
    have h := mixedJet_eq_positive_line χ j hj k 0 (by norm_num : (0 : ℝ)<2) hy u
    simp only [iteratedDeriv_zero] at h
    rw [← h,inv_mul_cancel_left₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hy.ne'))]
  rw [he]
  exact contDiff_const.mul (contDiff_const.mul
    (GL2LargeMellinTail.contDiff_spectral_integral χ j hj k (by norm_num) (by norm_num) hy))

end DirichletWeylBound.GL2GammaDerivative
