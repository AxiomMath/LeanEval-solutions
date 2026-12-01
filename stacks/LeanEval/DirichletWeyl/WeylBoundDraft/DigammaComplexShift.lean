module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DigammaHigherSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalPowerHeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma segment_shift_height {z u w : ℂ} (hz : 0 < z.re) (hu : 0 ≤ u.re)
    (hui : |u.im| ≤ |z.im|/2) (hw : w ∈ segment ℝ z (z+u)) :
    0 < w.re ∧ |z.im|/2 ≤ |w.im| := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  rw [AffineMap.lineMap_apply_module']
  simp only [add_sub_cancel_left, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_im, mul_im, add_zero]
  constructor
  · nlinarith [mul_nonneg ha.1 hu]
  · have hab : |a*u.im| ≤ |z.im|/2 := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)).trans (by simpa using hui)
    have h := abs_add_le (a*u.im+z.im) (-a*u.im)
    rw [show a*u.im+z.im+-a*u.im = z.im by ring] at h
    have he : |-a*u.im| = |a*u.im| := by rw [neg_mul, abs_neg]
    rw [he] at h
    linarith

lemma norm_digamma_series_derivative_le (n : ℕ) {z : ℂ} {t : ℝ}
    (hz : 0 < z.re) (ht : 1 ≤ t) (hzi : t/2 ≤ |z.im|) :
    ‖(-1 : ℂ)^n * ((n+1).factorial : ℂ) * (∑' m : ℕ, ((z+m)^(n+2))⁻¹)‖ ≤
      (32*4^n*((n+1).factorial : ℝ))/(1+t)^(n+1) := by
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_mul]
  calc
    _ ≤ ((n+1).factorial : ℝ) * (32*4^n/(1+t)^(n+1)) :=
      mul_le_mul_of_nonneg_left (inverse_power_height_sum n hz ht hzi) (by positivity)
    _ = _ := by ring

/-- Uniform complex-shift saving for every derivative of the actual digamma function. -/
lemma digamma_complex_shift_bound (n : ℕ) {z u : ℂ} (hz : 0 < z.re) (hu : 0 ≤ u.re)
    (ht : 1 ≤ |z.im|) (hui : |u.im| ≤ |z.im|/2) :
    ‖iteratedDeriv n digamma (z+u) - iteratedDeriv n digamma z‖ ≤
      (32*4^n*((n+1).factorial : ℝ))*‖u‖/(1+|z.im|)^(n+1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := iteratedDeriv n digamma)
    (f' := fun w => (-1 : ℂ)^n * ((n+1).factorial : ℂ) * (∑' m : ℕ, ((w+m)^(n+2))⁻¹))
    (fun w hw => (hasDerivAt_iteratedDeriv_digamma n (segment_shift_height hz hu hui hw).1).hasDerivWithinAt)
    (fun w hw => norm_digamma_series_derivative_le n (segment_shift_height hz hu hui hw).1 ht
      (segment_shift_height hz hu hui hw).2)
    (convex_segment z (z+u)) (left_mem_segment ℝ z (z+u)) (right_mem_segment ℝ z (z+u))
  simpa only [add_sub_cancel_left, div_mul_eq_mul_div] using h

/-- The exact requested uniform all-order statement, with an explicit admissible constant. -/
lemma digamma_complex_shift_decay (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ z u : ℂ, (1/8 : ℝ) ≤ z.re → 1 ≤ |z.im| → 0 ≤ u.re → |u.im| ≤ |z.im|/2 →
      ‖iteratedDeriv n digamma (z+u) - iteratedDeriv n digamma z‖ ≤
        C*‖u‖*(1+|z.im|)^(-((n+1 : ℕ) : ℝ)) := by
  refine ⟨32*4^n*((n+1).factorial : ℝ), by positivity, ?_⟩
  intro z u hz ht hu hui
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  exact digamma_complex_shift_bound n (by linarith) hu ht hui

end DirichletWeylBound.GammaEulerMellin
