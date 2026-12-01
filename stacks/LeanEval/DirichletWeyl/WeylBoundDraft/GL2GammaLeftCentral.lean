module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaCentralSaving

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex

lemma norm_difference_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) (ht : 2 ≤ |z.im|) {s : ℂ} (hs : 0 ≤ s.re) (hsi : |s.im| ≤ |z.im|/2) :
    ‖difference χ (z) s‖ ≤ 8*‖s‖/|z.im| := by
  have hp := parityShift_re_nonneg χ
  have ha : 0 < ((z+parityShift χ)/2).re := by
    rw [div_ofNat_re, add_re]
    positivity
  have hi : ((z+parityShift χ)/2).im = z.im/2 := by
    simp [parityShift_im]
  have habs : |z.im/2| = |z.im|/2 := by rw [abs_div]; norm_num
  have ht0 : 0 < |z.im| := by linarith
  have h := GammaEulerMellin.digamma_complex_shift_zero ha
    (u := s/2) (by rw [div_ofNat_re]; positivity)
    (by rw [hi,habs]; linarith)
    (by rw [div_ofNat_im, hi, habs, abs_div]; norm_num; linarith)
  rw [difference_eq_digamma χ hz
    (by rw [add_re]; linarith)]
  rw [show (z+s+parityShift χ)/2 =
    (z+parityShift χ)/2+s/2 by ring,
    norm_div, norm_ofNat]
  have hh := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
  rw [norm_div, norm_ofNat, hi, habs] at hh
  refine hh.trans ?_
  have hd : 0 < 1+|z.im|/2 := by positivity
  rw [show 16*(‖s‖/2)/(1+|z.im|/2)/2 = 4*‖s‖/(1+|z.im|/2) by ring]
  apply (div_le_div_iff₀ hd ht0).mpr
  nlinarith [norm_nonneg s]

lemma difference_reverse {q : ℕ} (χ : DirichletCharacter ℂ q) (z s : ℂ) :
    difference χ z s = -difference χ (z+s) (-s) := by
  simp [difference]

/-- The height saving survives moving the Mellin contour left of zero. -/
lemma norm_difference_left_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 4 ≤ |t|) {s : ℂ} (hs : -(1/4 : ℝ) ≤ s.re)
    (hsi : |s.im| ≤ |t|/4) :
    ‖difference χ (GL2ComplexWeight.point (t : ℂ)) s‖ ≤ 16*‖s‖/|t| := by
  have ht0 : 0 < |t| := by linarith
  by_cases hsp : 0 ≤ s.re
  · apply (norm_difference_central χ (by linarith) hsp (by linarith)).trans
    gcongr
    norm_num
  · rw [difference_reverse, norm_neg]
    have hz : 0 < (GL2ComplexWeight.point (t : ℂ)+s).re := by
      rw [add_re, point_real_re]
      linarith
    have hi : (GL2ComplexWeight.point (t : ℂ)+s).im = t+s.im := by
      simp [GL2ComplexWeight.point]
    have hab := abs_add_le (t+s.im) (-s.im)
    simp only [add_neg_cancel_right, abs_neg] at hab
    have hheight : |t|/2 ≤ |t+s.im| := by linarith
    have hh := norm_difference_of_re_pos χ hz
      (by rw [hi]; linarith) (s := -s) (by simp only [neg_re]; linarith)
      (by rw [neg_im, abs_neg, hi]; linarith)
    rw [norm_neg, hi] at hh
    apply hh.trans
    have hden : 0 < |t+s.im| := by linarith
    apply (div_le_div_iff₀ hden ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hheight (norm_nonneg s)]

/-- Actual first spectral derivative saving on central portions of both signed Mellin contours. -/
lemma norm_deriv_scaledIntegrand_left_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) {t : ℝ} (ht : 4 ≤ |t|) (y : ℝ) {s : ℂ}
    (hs : -(1/4 : ℝ) ≤ s.re) (hsi : |s.im| ≤ |t|/4) :
    ‖deriv (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
      GL2AFEWeight.integrand χ j u y s) t‖ ≤
      (32*(j : ℝ)*‖s‖/|t|) *
        ‖GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s‖ := by
  rw [deriv_scaledIntegrand_real χ j k t y (by linarith), norm_mul, norm_mul,
    norm_mul, norm_I, mul_one, Complex.norm_natCast]
  have hp := norm_difference_left_central χ ht hs hsi
  have hm := norm_difference_left_central χ (t := -t) (by simpa using ht) hs (by simpa using hsi)
  simp only [abs_neg] at hm
  have hd : ‖difference χ (AFEWeight.criticalPoint t) s -
      difference χ (AFEWeight.criticalPoint (-t)) s‖ ≤ 32*‖s‖/|t| := by
    calc
      _ ≤ ‖difference χ (AFEWeight.criticalPoint t) s‖ +
          ‖difference χ (AFEWeight.criticalPoint (-t)) s‖ := norm_sub_le _ _
      _ ≤ 16*‖s‖/|t|+16*‖s‖/|t| := add_le_add hp hm
      _ = _ := by ring
  calc
    _ ≤ ((j : ℝ)*‖GL2AFEWeightDerivative.multiplier k s *
        GL2AFEWeight.integrand χ j t y s‖) * (32*‖s‖/|t|) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.GL2GammaDerivative
