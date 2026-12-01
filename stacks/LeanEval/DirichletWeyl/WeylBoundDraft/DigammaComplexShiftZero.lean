module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DigammaDifferenceSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.InverseQuadraticHeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma norm_digamma_term_le {z u : ℂ} (hz : 0 < z.re) (hu : 0 ≤ u.re)
    (ht : 1 ≤ |z.im|) (hui : |u.im| ≤ |z.im|/2) (m : ℕ) :
    ‖u / ((z+m)*(z+u+m))‖ ≤ 2*‖u‖ / ((m : ℝ)^2 + |z.im|^2) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hzn : 0 < ‖z+m‖ := norm_pos_iff.mpr (add_nat_ne_zero hz m)
  have hzu : 0 < (z+u).re := by simp only [add_re]; linarith
  have hzun : 0 < ‖z+u+m‖ := norm_pos_iff.mpr (add_nat_ne_zero hzu m)
  have hshift : ‖z+m‖ ≤ 2*‖z+u+m‖ := by
    simpa only [add_assoc, add_comm (m : ℂ) u] using norm_shift_lower
      (z := z+m) (u := u) (by simp only [add_re, natCast_re]; linarith) hu (by simpa using hui)
  have hsq : (m : ℝ)^2+|z.im|^2 ≤ ‖z+m‖^2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero, sq_abs]
    nlinarith
  have hden : 0 < (m : ℝ)^2+|z.im|^2 := by positivity
  rw [norm_div, norm_mul]
  apply (div_le_div_iff₀ (mul_pos hzn hzun) hden).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg u),
    mul_le_mul_of_nonneg_left hshift (mul_nonneg (norm_nonneg u) hzn.le)]

lemma digamma_complex_shift_zero {z u : ℂ} (hz : 0 < z.re) (hu : 0 ≤ u.re)
    (ht : 1 ≤ |z.im|) (hui : |u.im| ≤ |z.im|/2) :
    ‖digamma (z+u) - digamma z‖ ≤ 16*‖u‖/(1+|z.im|) := by
  have hzu : 0 < (z+u).re := by simp only [add_re]; linarith
  have hlim := (tendsto_digamma_difference hz hzu).norm
  apply le_of_tendsto hlim
  filter_upwards with N
  calc
    _ ≤ ∑ m ∈ Finset.range (N+2), ‖u / ((z+m)*(z+u+m))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (N+2), 2*‖u‖/((m : ℝ)^2+|z.im|^2) :=
      Finset.sum_le_sum (fun m _ => norm_digamma_term_le hz hu ht hui m)
    _ = 2*‖u‖ * (∑ m ∈ Finset.range (N+2), 1/((m : ℝ)^2+|z.im|^2)) := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ 2*‖u‖*(4/|z.im|) := mul_le_mul_of_nonneg_left (sum_inverse_quadratic_le _ ht) (by positivity)
    _ ≤ 16*‖u‖/(1+|z.im|) := by
      have ht0 : 0 < |z.im| := by linarith
      rw [show 2*‖u‖*(4/|z.im|) = 8*‖u‖/|z.im| by ring]
      apply (div_le_div_iff₀ ht0 (by positivity : 0 < 1+|z.im|)).mpr
      nlinarith [norm_nonneg u]

end DirichletWeylBound.GammaEulerMellin
