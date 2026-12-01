module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaLeftCentral
public import LeanEval.DirichletWeyl.WeylBoundDraft.DigammaComplexShift

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex Set Filter
open scoped Topology

/-- All derivatives of the genuine character Gamma log difference, with exact Γℝ scaling. -/
lemma iteratedDeriv_difference_eq_digamma {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {z s : ℂ} (hz : 0 < z.re) (hzs : 0 < (z+s).re) :
    iteratedDeriv n (fun w : ℂ => difference χ w s) z =
      (1/2 : ℂ)^(n+1) *
        (iteratedDeriv n digamma ((z+s+parityShift χ)/2) -
         iteratedDeriv n digamma ((z+parityShift χ)/2)) := by
  induction n generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [difference_eq_digamma χ hz hzs]
    ring
  | succ n ih =>
    have hp := parityShift_re_nonneg χ
    have ha : 0 < ((z+s+parityShift χ)/2).re := by
      rw [div_ofNat_re, add_re]
      positivity
    have hb : 0 < ((z+parityShift χ)/2).re := by
      rw [div_ofNat_re, add_re]
      positivity
    have he : iteratedDeriv n (fun w : ℂ => difference χ w s) =ᶠ[𝓝 z]
        (fun w : ℂ => (1/2 : ℂ)^(n+1) *
          (iteratedDeriv n digamma ((w+s+parityShift χ)/2) -
           iteratedDeriv n digamma ((w+parityShift χ)/2))) := by
      have ho : IsOpen {w : ℂ | 0 < w.re ∧ 0 < (w+s).re} :=
        (isOpen_lt continuous_const continuous_re).inter
          (isOpen_lt continuous_const (continuous_re.comp (continuous_id.add_const s)))
      filter_upwards [ho.mem_nhds ⟨hz,hzs⟩] with w hw
      exact ih hw.1 hw.2
    have hd (b : ℂ) (hb : 0 < ((z+b)/2).re) :
        HasDerivAt (fun w : ℂ => iteratedDeriv n digamma ((w+b)/2))
          (iteratedDeriv (n+1) digamma ((z+b)/2) / 2) z := by
      have h := ((GammaEulerMellin.hasDerivAt_iteratedDeriv_digamma n hb).differentiableAt.hasDerivAt).comp z
        (((hasDerivAt_id z).add_const b).div_const (2 : ℂ))
      have e : iteratedDeriv (n+1) digamma ((z+b)/2) / 2 =
          deriv (iteratedDeriv n digamma) ((z+b)/2) * (1/2 : ℂ) := by
        rw [iteratedDeriv_succ]; ring
      rw [e]
      exact h
    have hda := hd (s+parityShift χ) (by simpa only [add_assoc] using ha)
    have hdb := hd (parityShift χ) hb
    rw [iteratedDeriv_succ, he.deriv_eq]
    have h := ((hda.sub hdb).const_mul ((1/2 : ℂ)^(n+1))).deriv
    calc
      _ = (1/2 : ℂ)^(n+1) *
          (iteratedDeriv (n+1) digamma ((z+s+parityShift χ)/2)/2 -
           iteratedDeriv (n+1) digamma ((z+parityShift χ)/2)/2) := by
        simpa only [add_assoc, Pi.sub_apply] using h
      _ = _ := by rw [pow_succ]; ring

/-- Uniform all-order inverse-height saving for arbitrary rightward Mellin shifts. -/
lemma norm_iteratedDeriv_difference_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) (ht : 2 ≤ |z.im|) {s : ℂ}
    (hs : 0 ≤ s.re) (hsi : |s.im| ≤ |z.im|/2) :
    ‖iteratedDeriv n (fun w : ℂ => difference χ w s) z‖ ≤
      (16*4^n*((n+1).factorial : ℝ))*‖s‖/|z.im|^(n+1) := by
  have hp := parityShift_re_nonneg χ
  have ha : 0 < ((z+parityShift χ)/2).re := by
    rw [div_ofNat_re, add_re]
    positivity
  have hi : ((z+parityShift χ)/2).im = z.im/2 := by simp [parityShift_im]
  have habs : |z.im/2| = |z.im|/2 := by rw [abs_div]; norm_num
  have ht0 : 0 < |z.im| := by linarith
  have h := GammaEulerMellin.digamma_complex_shift_bound n ha
    (u := s/2) (by rw [div_ofNat_re]; positivity)
    (by rw [hi,habs]; linarith)
    (by rw [div_ofNat_im, hi, habs, abs_div]; norm_num; linarith)
  rw [iteratedDeriv_difference_eq_digamma χ n hz (by rw [add_re]; linarith),
    show (z+s+parityShift χ)/2 = (z+parityShift χ)/2+s/2 by ring,
    norm_mul, norm_pow, norm_div, norm_one, norm_ofNat]
  rw [norm_div, norm_ofNat, hi, habs] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/2 : ℝ)^(n+1))).trans
  have hh : |z.im|/2 ≤ 1+|z.im|/2 := by linarith
  have hg := div_le_div_of_nonneg_left
    (show 0 ≤ (32*4^n*((n+1).factorial : ℝ))*(‖s‖/2) by positivity)
    (pow_pos (by positivity : 0 < |z.im|/2) (n+1))
    (pow_le_pow_left₀ (by positivity) hh (n+1))
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (1/2 : ℝ)^(n+1))).trans_eq
  rw [div_pow, one_pow, div_pow]
  field_simp
  ring

lemma iteratedDeriv_difference_reverse {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (z s : ℂ) :
    iteratedDeriv n (fun w : ℂ => difference χ w s) z =
      -iteratedDeriv n (fun w : ℂ => difference χ w (-s)) (z+s) := by
  have he : (fun w : ℂ => difference χ w s) =
      fun w : ℂ => -(difference χ (w+s) (-s)) := funext fun w => difference_reverse χ w s
  rw [he, iteratedDeriv_fun_neg]
  congr 1
  exact congrFun (iteratedDeriv_comp_add_const n (fun w : ℂ => difference χ w (-s)) s) z

/-- All-order logarithmic savings hold on central parts of left-shifted contours as well. -/
lemma norm_iteratedDeriv_difference_left_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {t : ℝ} (ht : 4 ≤ |t|) {s : ℂ} (hs : -(1/4 : ℝ) ≤ s.re)
    (hsi : |s.im| ≤ |t|/4) :
    ‖iteratedDeriv n (fun w : ℂ => difference χ w s) (GL2ComplexWeight.point (t : ℂ))‖ ≤
      (16*4^n*((n+1).factorial : ℝ))*2^(n+1)*‖s‖/|t|^(n+1) := by
  have ht0 : 0 < |t| := by linarith
  have hc : 0 ≤ 16*4^n*((n+1).factorial : ℝ) := by positivity
  by_cases hsp : 0 ≤ s.re
  · have h := norm_iteratedDeriv_difference_of_re_pos χ n
      (by rw [point_real_re]; norm_num) (z := GL2ComplexWeight.point (t : ℂ))
      (by simpa [GL2ComplexWeight.point] using (show 2 ≤ |t| by linarith)) hsp
      (by simpa [GL2ComplexWeight.point] using (show |s.im| ≤ |t|/2 by linarith))
    simp only [GL2ComplexWeight.point, add_im, div_ofNat_im, one_im, mul_im, I_re, I_im,
      ofReal_re, ofReal_im, zero_mul, one_mul, zero_add, zero_div] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (norm_nonneg s)
  · rw [iteratedDeriv_difference_reverse, norm_neg]
    have hz : 0 < (GL2ComplexWeight.point (t : ℂ)+s).re := by
      rw [add_re, point_real_re]
      linarith
    have hi : (GL2ComplexWeight.point (t : ℂ)+s).im = t+s.im := by simp [GL2ComplexWeight.point]
    have hab := abs_add_le (t+s.im) (-s.im)
    simp only [add_neg_cancel_right, abs_neg] at hab
    have hheight : |t|/2 ≤ |t+s.im| := by linarith
    have hh := norm_iteratedDeriv_difference_of_re_pos χ n hz
      (by rw [hi]; linarith) (s := -s) (by simp only [neg_re]; linarith)
      (by rw [neg_im, abs_neg, hi]; linarith)
    rw [norm_neg, hi] at hh
    apply hh.trans
    have hb := div_le_div_of_nonneg_left (mul_nonneg hc (norm_nonneg s))
      (pow_pos (by positivity : 0 < |t|/2) (n+1))
      (pow_le_pow_left₀ (by positivity) hheight (n+1))
    apply hb.trans_eq
    rw [div_pow]
    field_simp

end DirichletWeylBound.GL2GammaDerivative
