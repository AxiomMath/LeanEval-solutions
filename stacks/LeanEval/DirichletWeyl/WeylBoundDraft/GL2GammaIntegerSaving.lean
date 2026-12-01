module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaDigamma

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex

lemma parityShift_im {q : ℕ} (χ : DirichletCharacter ℂ q) : (parityShift χ).im = 0 := by
  classical
  unfold parityShift
  split_ifs <;> simp

lemma norm_inverse_parity_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    ‖((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2 + (k : ℂ))⁻¹‖ ≤ 2/|t| := by
  have ha : 0 < |t| := abs_pos.mpr ht
  have hi : ((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2 + (k : ℂ)).im = t/2 := by
    simp [GL2ComplexWeight.point, parityShift_im]
  have hn := Complex.abs_im_le_norm ((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2 + (k : ℂ))
  rw [hi, abs_div, abs_of_pos (by norm_num : (0 : ℝ)<2)] at hn
  rw [norm_inv]
  calc
    _ ≤ (|t|/2)⁻¹ := inv_anti₀ (by positivity) hn
    _ = 2/|t| := by ring

/-- The logarithmic derivative gains one true height power for every even integer shift. -/
lemma norm_difference_even_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    ‖difference χ (GL2ComplexWeight.point (t : ℂ)) (2*(m : ℂ))‖ ≤ (m : ℝ)/|t| := by
  rw [difference_even_nat χ (by rw [point_real_re]; norm_num), norm_div]
  simp only [norm_ofNat]
  calc
    _ ≤ (∑ k ∈ Finset.range m, ‖((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2+k)⁻¹‖)/2 :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num)
    _ ≤ (∑ _k ∈ Finset.range m, 2/|t|)/2 := by
      gcongr with k hk
      exact norm_inverse_parity_term χ ht k
    _ = _ := by simp; ring

/-- Exact real spectral derivative, expressed as the original integrand times its log derivative. -/
lemma deriv_scaledIntegrand_real {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    deriv (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
      GL2AFEWeight.integrand χ j u y s) t =
      (j : ℂ) * (GL2AFEWeightDerivative.multiplier k s *
        GL2AFEWeight.integrand χ j t y s) * I *
        (difference χ (AFEWeight.criticalPoint t) s -
         difference χ (AFEWeight.criticalPoint (-t)) s) := by
  rw [(hasDerivAt_scaledIntegrand_real χ j k t y hs).deriv]
  cases j with
  | zero => simp
  | succ j => simp only [Nat.add_sub_cancel, GL2AFEWeight.integrand, pow_succ]; ring

/-- A relative spectral derivative bound for the literal GL₂ integrand at even integer shifts. -/
lemma norm_deriv_scaledIntegrand_even_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k m : ℕ) {t : ℝ} (ht : t ≠ 0) (y : ℝ) :
    ‖deriv (fun u : ℝ => GL2AFEWeightDerivative.multiplier k (2*(m : ℂ)) *
      GL2AFEWeight.integrand χ j u y (2*(m : ℂ))) t‖ ≤
      (2*(j : ℝ)*(m : ℝ)/|t|) *
        ‖GL2AFEWeightDerivative.multiplier k (2*(m : ℂ)) *
          GL2AFEWeight.integrand χ j t y (2*(m : ℂ))‖ := by
  have hs : -(1/2 : ℝ) < (2*(m : ℂ)).re := by
    have hm : 0 ≤ (2*(m : ℂ)).re := by simp
    linarith
  rw [deriv_scaledIntegrand_real χ j k t y hs,
    norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_natCast]
  have hp := norm_difference_even_nat χ ht m
  have hm := norm_difference_even_nat χ (neg_ne_zero.mpr ht) m
  simp only [abs_neg] at hm
  have hd : ‖difference χ (AFEWeight.criticalPoint t) (2*(m : ℂ)) -
      difference χ (AFEWeight.criticalPoint (-t)) (2*(m : ℂ))‖ ≤ 2*(m : ℝ)/|t| := by
    calc
      _ ≤ ‖difference χ (AFEWeight.criticalPoint t) (2*(m : ℂ))‖ +
          ‖difference χ (AFEWeight.criticalPoint (-t)) (2*(m : ℂ))‖ := norm_sub_le _ _
      _ ≤ (m : ℝ)/|t|+(m : ℝ)/|t| := add_le_add hp hm
      _ = _ := by ring
  calc
    _ ≤ ((j : ℝ)*‖GL2AFEWeightDerivative.multiplier k (2*(m : ℂ)) *
        GL2AFEWeight.integrand χ j t y (2*(m : ℂ))‖) * (2*(m : ℝ)/|t|) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.GL2GammaDerivative
