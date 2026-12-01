module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex

namespace DirichletWeylBound.GammaEulerMellin

/-- A telescoping majorant giving the inverse-height gain. -/
lemma inverse_quadratic_le_telescope (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 / ((m : ℝ)^2 + t^2) ≤
      4 * ((1 / ((m : ℝ)+t)) - (1 / ((m : ℝ)+1+t))) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmt : 0 < (m : ℝ)+t := by linarith
  have hmt1 : 0 < (m : ℝ)+1+t := by linarith
  have hsq : 0 < (m : ℝ)^2+t^2 := by positivity
  have hm2 : (m : ℝ) ≤ (m : ℝ)^2 := by simpa only [pow_two] using (show (m : ℝ) ≤ (m : ℝ)*(m : ℝ) by exact_mod_cast Nat.le_mul_self m)
  have ht2 : t ≤ t^2 := by nlinarith
  have hden : ((m : ℝ)+t)*((m : ℝ)+1+t) ≤ 4*((m : ℝ)^2+t^2) := by
    nlinarith [sq_nonneg ((m : ℝ)-t)]
  have heq : (1 / ((m : ℝ)+t)) - (1 / ((m : ℝ)+1+t)) =
      1 / (((m : ℝ)+t)*((m : ℝ)+1+t)) := by
    field_simp
    ring
  rw [heq]
  apply (div_le_iff₀ hsq).mpr
  rw [mul_assoc, one_div, ← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hmt hmt1)).mpr (by nlinarith)

lemma sum_inverse_quadratic_le (N : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ∑ m ∈ Finset.range N, 1 / ((m : ℝ)^2+t^2) ≤ 4 / t := by
  calc
    _ ≤ ∑ m ∈ Finset.range N, 4 * (1/((m : ℝ)+t) - 1/((m : ℝ)+1+t)) :=
      Finset.sum_le_sum (fun m _ => inverse_quadratic_le_telescope m ht)
    _ = 4 * (1/t - 1/((N : ℝ)+t)) := by
      rw [← Finset.mul_sum]
      congr 1
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    _ ≤ 4/t := by
      have : 0 ≤ 1/((N : ℝ)+t) := by positivity
      simp only [div_eq_mul_inv, one_mul] at this ⊢
      nlinarith

lemma norm_shift_lower {z u : ℂ} (hz : 0 ≤ z.re) (hu : 0 ≤ u.re)
    (hui : |u.im| ≤ |z.im|/2) : ‖z‖ ≤ 2*‖z+u‖ := by
  have hi : |z.im| ≤ 2*|(z+u).im| := by
    have h := abs_add_le (z.im+u.im) (-u.im)
    simp only [add_neg_cancel_right, abs_neg] at h
    simp only [add_im]
    linarith
  have hre : z.re^2 ≤ (z+u).re^2 := by simp only [add_re]; nlinarith
  have him : z.im^2 ≤ 4*(z+u).im^2 := by
    nlinarith [sq_abs z.im, sq_abs (z+u).im, abs_nonneg z.im, abs_nonneg (z+u).im]
  have hn := norm_nonneg z
  have hn' := norm_nonneg (z+u)
  have hn2 := Complex.sq_norm z
  have hn2' := Complex.sq_norm (z+u)
  simp only [normSq_apply] at hn2 hn2'
  nlinarith [sq_nonneg (z+u).re]

end DirichletWeylBound.GammaEulerMellin
