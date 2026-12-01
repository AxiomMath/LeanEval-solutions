module

public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MellinStripBound

open Complex MeasureTheory Set

lemma kernel_norm_bound (f : ℝ → ℂ) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b)
    {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ)^(s-1)*f y‖ ≤
      ‖(y : ℂ)^((a : ℂ)-1)*f y‖ + ‖(y : ℂ)^((b : ℂ)-1)*f y‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, sub_re, ofReal_re, one_re]
  by_cases h : 1 ≤ y
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))
      (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hy (le_of_lt (lt_of_not_ge h))
      (by linarith)) (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

/-- Endpoint absolute Mellin integrals bound the full intervening vertical strip. -/
theorem norm_mellin_le (f : ℝ → ℂ) {a b : ℝ}
    (hfa : MellinConvergent f (a : ℂ)) (hfb : MellinConvergent f (b : ℂ))
    {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) :
    ‖mellin f s‖ ≤
      (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^((a : ℂ)-1)*f y‖) +
      (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^((b : ℂ)-1)*f y‖) := by
  have hia : IntegrableOn (fun y : ℝ => ‖(y : ℂ)^((a : ℂ)-1)*f y‖) (Ioi 0) := by
    simpa only [MellinConvergent, IntegrableOn, smul_eq_mul] using hfa.norm
  have hib : IntegrableOn (fun y : ℝ => ‖(y : ℂ)^((b : ℂ)-1)*f y‖) (Ioi 0) := by
    simpa only [MellinConvergent, IntegrableOn, smul_eq_mul] using hfb.norm
  rw [← integral_add hia hib]
  apply norm_integral_le_of_norm_le (hia.add hib)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact kernel_norm_bound f ha hb hy

/-- Global absolute Mellin convergence gives a finite uniform bound on every closed real strip. -/
theorem exists_strip_bound (f : ℝ → ℂ) (hf : ∀ s : ℂ, MellinConvergent f s) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let C := (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^((a : ℂ)-1)*f y‖) +
    (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^((b : ℂ)-1)*f y‖)
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  exact ⟨C+1, by positivity, fun s ha hb => (norm_mellin_le f (hf _) (hf _) ha hb).trans (by dsimp [C]; linarith)⟩

end DirichletWeylBound.MellinStripBound
