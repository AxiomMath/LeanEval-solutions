module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaIntegerSaving
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex Filter Set
open scoped Topology

lemma difference_even_nat_unscaled {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    difference χ z (2*(m : ℂ)) =
      ∑ k ∈ Finset.range m, (z+parityShift χ+2*(k : ℂ))⁻¹ := by
  rw [difference_even_nat χ hz, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (z+parityShift χ)/2+(k : ℂ) = (z+parityShift χ+2*(k : ℂ))/2 := by ring
  rw [he, inv_div]
  ring

/-- All complex derivatives of the true even-shift log difference are finite rational sums. -/
lemma iteratedDeriv_difference_even_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv n (fun w : ℂ => difference χ w (2*(m : ℂ))) z =
      (-1 : ℂ)^n * (n.factorial : ℂ) *
        ∑ k ∈ Finset.range m, (z+parityShift χ+2*(k : ℂ))^(-1-(n : ℤ)) := by
  have he : (fun w : ℂ => difference χ w (2*(m : ℂ))) =ᶠ[𝓝 z]
      (fun w : ℂ => ∑ k ∈ Finset.range m, (w+(parityShift χ+2*(k : ℂ)))⁻¹) := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)] with w hw
    simpa only [add_assoc] using difference_even_nat_unscaled χ hw m
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_inverse_translate, ← Finset.mul_sum, add_assoc]
  · intro k hk
    apply ContDiffAt.inv
    · fun_prop
    · apply ne_of_apply_ne Complex.re
      have hp := parityShift_re_nonneg χ
      simp only [add_re, zero_re]
      have hk0 : 0 ≤ (2*(k : ℂ)).re := by simp
      linarith

/-- Uniform height savings at every derivative order, for the genuine even-shift difference. -/
lemma norm_iteratedDeriv_difference_even_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖iteratedDeriv n (fun w : ℂ => difference χ w (2*(m : ℂ)))
      (GL2ComplexWeight.point (t : ℂ))‖ ≤
        (n.factorial : ℝ)*(m : ℝ)/|t|^(n+1) := by
  rw [iteratedDeriv_difference_even_nat χ n m (by rw [point_real_re]; norm_num),
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have hb (k : ℕ) :
      ‖(GL2ComplexWeight.point (t : ℂ)+parityShift χ+2*(k : ℂ))^(-1-(n : ℤ))‖ ≤
        1/|t|^(n+1) := by
    have he : (-1-(n : ℤ)) = -((n+1 : ℕ) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, norm_inv, norm_pow]
    have hn := Complex.abs_im_le_norm (GL2ComplexWeight.point (t : ℂ)+parityShift χ+2*(k : ℂ))
    have hi : (GL2ComplexWeight.point (t : ℂ)+parityShift χ+2*(k : ℂ)).im = t := by
      simp [GL2ComplexWeight.point, parityShift_im]
    rw [hi] at hn
    exact (inv_anti₀ (pow_pos (abs_pos.mpr ht) _) (pow_le_pow_left₀ (abs_nonneg t) hn _)).trans_eq (one_div _).symm
  calc
    _ ≤ (n.factorial : ℝ) * ∑ k ∈ Finset.range m,
        ‖(GL2ComplexWeight.point (t : ℂ)+parityShift χ+2*(k : ℂ))^(-1-(n : ℤ))‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (n.factorial : ℝ) * ∑ _k ∈ Finset.range m, 1/|t|^(n+1) := by
      gcongr with k hk
      exact hb k
    _ = _ := by simp; ring

end DirichletWeylBound.GL2GammaDerivative
