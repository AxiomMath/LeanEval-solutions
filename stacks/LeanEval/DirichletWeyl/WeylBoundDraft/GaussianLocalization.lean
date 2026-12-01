module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentDefinitions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

/-- The analytic factor whose boundary norm retains the vanishing Eisenstein weight. -/
noncomputable def weightedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  z / (1 + z) * χ.LFunction (1 / 2 + z) ^ 3

theorem gaussian_norm_sq (x y : ℝ) :
    ‖Complex.exp (((x : ℂ) + I * y) ^ 2)‖ ^ 2 = Real.exp (2 * x ^ 2 - 2 * y ^ 2) := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp [pow_two]
  ring

theorem norm_rational_weight_sq (x y : ℝ) :
    ‖((x : ℂ) + I * y) / (1 + ((x : ℂ) + I * y))‖ ^ 2 =
      (x ^ 2 + y ^ 2) / ((1 + x) ^ 2 + y ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div]
  simp [Complex.normSq_apply, pow_two]

theorem norm_rational_weight_sq_le_one (x y : ℝ) (hx : -(1 / 2 : ℝ) ≤ x) :
    ‖((x : ℂ) + I * y) / (1 + ((x : ℂ) + I * y))‖ ^ 2 ≤ 1 := by
  rw [norm_rational_weight_sq]
  have hd : 0 < (1 + x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  apply (div_le_one hd).mpr
  nlinarith

theorem rational_weight_reflection (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    ‖((-x : ℝ) : ℂ) + I * y‖ ^ 2 /
        ‖1 + (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤
      (25 / 9 : ℝ) *
        (‖(x : ℂ) + I * y‖ ^ 2 / ‖1 + ((x : ℂ) + I * y)‖ ^ 2) := by
  have hm : 0 < (1 - x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hp : 0 < (1 + x) ^ 2 + y ^ 2 := by positivity
  have hd : (1 + x) ^ 2 + y ^ 2 ≤ (25 / 9 : ℝ) * ((1 - x) ^ 2 + y ^ 2) := by
    have := mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ (4 : ℝ) - x)
    nlinarith [sq_nonneg y]
  simp only [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im,
    ofReal_re, ofReal_im, one_re, one_im, zero_mul, zero_sub, one_mul, mul_zero,
    zero_add]
  simp only [neg_zero, add_zero, ← pow_two, neg_sq, ← sub_eq_add_neg]
  have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ x ^ 2 + y ^ 2)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hm hp).mpr
  convert h using 1
  ring

theorem norm_weightedLFunction_axis_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖weightedLFunction χ (I * u)‖ ^ 2 = weightedSixth q χ u := by
  unfold weightedLFunction weightedSixth eisensteinWeight
  rw [norm_mul, mul_pow, norm_pow]
  have hw := norm_rational_weight_sq 0 u
  simp only [ofReal_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, one_pow] at hw
  rw [hw]
  ring

theorem differentiableAt_weightedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {z : ℂ} (hz : 1 + z ≠ 0) :
    DifferentiableAt ℂ (weightedLFunction χ) z := by
  have hL := χ.differentiable_LFunction hχ
  unfold weightedLFunction
  fun_prop

/-- Remove the simple zero from the weighted Gaussian without a singular quotient. -/
noncomputable def unweightedGaussian {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  (χ.LFunction (1 / 2 + z) ^ 3 / (1 + z)) * Complex.exp (z ^ 2)

theorem mul_unweightedGaussian {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    z * unweightedGaussian χ z = weightedLFunction χ z * Complex.exp (z ^ 2) := by
  unfold unweightedGaussian weightedLFunction
  ring

theorem differentiableAt_unweightedGaussian {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {z : ℂ} (hz : 1 + z ≠ 0) :
    DifferentiableAt ℂ (unweightedGaussian χ) z := by
  have hL := χ.differentiable_LFunction hχ
  unfold unweightedGaussian
  fun_prop

theorem norm_unweightedGaussian_axis_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖unweightedGaussian χ (I * t)‖ ^ 2 =
      (‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 / (1 + t ^ 2)) * Real.exp (-2 * t ^ 2) := by
  have hden : ‖1 + I * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hg := gaussian_norm_sq 0 t
  simp only [ofReal_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_sub] at hg
  unfold unweightedGaussian
  rw [norm_mul, mul_pow, norm_div, div_pow, norm_pow, hden, hg]
  ring_nf

theorem norm_critical_pow_six_le_unweightedGaussian {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
      (2 * Real.exp 2) * ‖unweightedGaussian χ (I * t)‖ ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have hsq := mul_self_le_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hid : (1 + t ^ 2) * Real.exp (2 * t ^ 2) *
      ‖unweightedGaussian χ (I * t)‖ ^ 2 = ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 := by
    rw [norm_unweightedGaussian_axis_sq]
    have he : Real.exp (2 * t ^ 2) * Real.exp (-2 * t ^ 2) = 1 := by
      rw [← Real.exp_add]
      simp [neg_mul]
    have hne : 1 + t ^ 2 ≠ 0 := by positivity
    calc
      (1 + t ^ 2) * Real.exp (2 * t ^ 2) *
          (‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 / (1 + t ^ 2) * Real.exp (-2 * t ^ 2)) =
          ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 *
            (Real.exp (2 * t ^ 2) * Real.exp (-2 * t ^ 2)) := by field_simp
      _ = _ := by rw [he, mul_one]
  rw [← hid]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (by nlinarith : 1 + t ^ 2 ≤ 2)
    (Real.exp_le_exp.mpr (by nlinarith : 2 * t ^ 2 ≤ 2))
    (Real.exp_nonneg _) (by norm_num)

end DirichletWeylBound
