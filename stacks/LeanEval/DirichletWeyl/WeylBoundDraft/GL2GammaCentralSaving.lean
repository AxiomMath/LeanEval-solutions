module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaIntegerJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.DigammaComplexShiftZero

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex

/-- The actual character Gamma quotient has an absolutely convergent cancellation series. -/
lemma hasSum_difference {q : ℕ} (χ : DirichletCharacter ℂ q) {z s : ℂ}
    (hz : 0 < z.re) (hzs : 0 < (z+s).re) :
    HasSum (fun k : ℕ => s/((z+parityShift χ+2*(k : ℂ)) *
      (z+s+parityShift χ+2*(k : ℂ)))) (difference χ z s) := by
  have hp := parityShift_re_nonneg χ
  have ha : 0 < ((z+parityShift χ)/2).re := by
    simp only [div_ofNat_re, add_re]
    positivity
  have hb : 0 < ((z+parityShift χ)/2+s/2).re := by
    rw [show (z+parityShift χ)/2+s/2 = (z+s+parityShift χ)/2 by ring]
    simp only [div_ofNat_re, add_re] at *
    linarith
  have h := (GammaEulerMellin.hasSum_digamma_difference ha hb).div_const (2 : ℂ)
  rw [difference_eq_digamma χ hz hzs,
    show (z+s+parityShift χ)/2 = (z+parityShift χ)/2+s/2 by ring]
  refine HasSum.congr_fun h ?_
  intro k
  have he : ((z+parityShift χ)/2+(k : ℂ)) = (z+parityShift χ+2*(k : ℂ))/2 := by ring
  have hf : ((z+parityShift χ)/2+s/2+(k : ℂ)) = (z+s+parityShift χ+2*(k : ℂ))/2 := by ring
  rw [he,hf]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma difference_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) {z s : ℂ}
    (hz : 0 < z.re) (hzs : 0 < (z+s).re) :
    difference χ z s = ∑' k : ℕ, s/((z+parityShift χ+2*(k : ℂ)) *
      (z+s+parityShift χ+2*(k : ℂ))) :=
  (hasSum_difference χ hz hzs).tsum_eq.symm

/-- True inverse-height saving for arbitrary central Mellin shifts. -/
lemma norm_difference_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ} (hs : 0 ≤ s.re) (hsi : |s.im| ≤ |t|/2) :
    ‖difference χ (GL2ComplexWeight.point (t : ℂ)) s‖ ≤ 8*‖s‖/|t| := by
  have hp := parityShift_re_nonneg χ
  have ha : 0 < ((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2).re := by
    rw [div_ofNat_re, add_re, point_real_re]
    positivity
  have hi : ((GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2).im = t/2 := by
    simp [GL2ComplexWeight.point, parityShift_im]
  have habs : |t/2| = |t|/2 := by rw [abs_div]; norm_num
  have ht0 : 0 < |t| := by linarith
  have h := GammaEulerMellin.digamma_complex_shift_zero ha
    (u := s/2) (by rw [div_ofNat_re]; positivity)
    (by rw [hi,habs]; linarith)
    (by rw [div_ofNat_im, hi, habs, abs_div]; norm_num; linarith)
  rw [difference_eq_digamma χ (by rw [point_real_re]; norm_num)
    (by rw [add_re, point_real_re]; linarith)]
  rw [show (GL2ComplexWeight.point (t : ℂ)+s+parityShift χ)/2 =
    (GL2ComplexWeight.point (t : ℂ)+parityShift χ)/2+s/2 by ring,
    norm_div, norm_ofNat]
  have hh := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
  rw [norm_div, norm_ofNat, hi, habs] at hh
  refine hh.trans ?_
  have hd : 0 < 1+|t|/2 := by positivity
  rw [show 16*(‖s‖/2)/(1+|t|/2)/2 = 4*‖s‖/(1+|t|/2) by ring]
  apply (div_le_div_iff₀ hd ht0).mpr
  nlinarith [norm_nonneg s]

/-- The central spectral derivative bound applies to the literal GL₂ Mellin integrand. -/
lemma norm_deriv_scaledIntegrand_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) {t : ℝ} (ht : 2 ≤ |t|) (y : ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (hsi : |s.im| ≤ |t|/2) :
    ‖deriv (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
      GL2AFEWeight.integrand χ j u y s) t‖ ≤
      (16*(j : ℝ)*‖s‖/|t|) *
        ‖GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s‖ := by
  rw [deriv_scaledIntegrand_real χ j k t y (by linarith), norm_mul, norm_mul,
    norm_mul, norm_I, mul_one, Complex.norm_natCast]
  have hp := norm_difference_central χ ht hs hsi
  have hm := norm_difference_central χ (t := -t) (by simpa using ht) hs (by simpa using hsi)
  simp only [abs_neg] at hm
  have hd : ‖difference χ (AFEWeight.criticalPoint t) s -
      difference χ (AFEWeight.criticalPoint (-t)) s‖ ≤ 16*‖s‖/|t| := by
    calc
      _ ≤ ‖difference χ (AFEWeight.criticalPoint t) s‖ +
          ‖difference χ (AFEWeight.criticalPoint (-t)) s‖ := norm_sub_le _ _
      _ ≤ 8*‖s‖/|t|+8*‖s‖/|t| := add_le_add hp hm
      _ = _ := by ring
  calc
    _ ≤ ((j : ℝ)*‖GL2AFEWeightDerivative.multiplier k s *
        GL2AFEWeight.integrand χ j t y s‖) * (16*‖s‖/|t|) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.GL2GammaDerivative
