module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalPowerSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.InverseQuadraticHeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma inverse_power_height_term (n m : ℕ) {z : ℂ} {t : ℝ}
    (hz : 0 < z.re) (ht : 1 ≤ t) (hzi : t/2 ≤ |z.im|) :
    ‖((z+m)^(n+2))⁻¹‖ ≤ (4/(1+t))^n * (4 / ((m : ℝ)^2+t^2)) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hN : 0 < ‖z+m‖ := norm_pos_iff.mpr (add_nat_ne_zero hz m)
  have hi : t/2 ≤ ‖z+m‖ := hzi.trans (by simpa using abs_im_le_norm (z+m))
  have hrec : ‖z+m‖⁻¹ ≤ 4/(1+t) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hN (by positivity : 0< (1+t))).mpr
    nlinarith
  have hsq : (m : ℝ)^2+t^2 ≤ 4*‖z+m‖^2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
    have habs : |z.im|^2 = z.im^2 := sq_abs _
    nlinarith [sq_nonneg z.re, mul_nonneg hz.le hm]
  have hrec2 : (‖z+m‖^2)⁻¹ ≤ 4/((m : ℝ)^2+t^2) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (pow_pos hN _) (by positivity : 0<(m : ℝ)^2+t^2)).mpr
    simpa using hsq
  rw [norm_inv, norm_pow, pow_add, mul_inv, ← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrec n) hrec2 (by positivity) (by positivity)

lemma inverse_power_height_sum (n : ℕ) {z : ℂ} {t : ℝ}
    (hz : 0 < z.re) (ht : 1 ≤ t) (hzi : t/2 ≤ |z.im|) :
    ‖∑' m : ℕ, ((z+m)^(n+2))⁻¹‖ ≤ 32*4^n/(1+t)^(n+1) := by
  have hlim := ((summable_inverse_power (by omega : 2 ≤ n+2) hz).hasSum.tendsto_sum_nat).norm
  apply le_of_tendsto hlim
  filter_upwards with N
  calc
    _ ≤ ∑ m ∈ Finset.range N, ‖((z+m)^(n+2))⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range N, (4/(1+t))^n * (4/((m : ℝ)^2+t^2)) :=
      Finset.sum_le_sum (fun m _ => inverse_power_height_term n m hz ht hzi)
    _ = (4/(1+t))^n * 4 * (∑ m ∈ Finset.range N, 1/((m : ℝ)^2+t^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ ≤ (4/(1+t))^n * 4 * (4/t) := mul_le_mul_of_nonneg_left (sum_inverse_quadratic_le N ht) (by positivity)
    _ ≤ (4/(1+t))^n * (32/(1+t)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show 4*(4/t) = 16/t by ring]
      apply (div_le_div_iff₀ (by positivity : 0<t) (by positivity : 0<1+t)).mpr
      nlinarith
    _ = 32*4^n/(1+t)^(n+1) := by
      rw [div_pow, pow_succ, div_mul_div_comm, mul_comm (4^n) 32]

end DirichletWeylBound.GammaEulerMellin
