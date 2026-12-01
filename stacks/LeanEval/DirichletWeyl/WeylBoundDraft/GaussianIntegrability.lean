module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentBasics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex MeasureTheory Filter

/-- Exponential growth is dominated by any translated Gaussian. -/
theorem integrable_gaussian_mul_of_exp_bound {F : ℝ → ℝ}
    (hF : Continuous F) {A B b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b)
    (hbound : ∀ u : ℝ, ‖F u‖ ≤ A * Real.exp (B * |u|)) (t : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-b * (u - t) ^ 2) * F u) := by
  have hhalf : 0 < b / 2 := by positivity
  have hgauss : Integrable (fun u : ℝ => Real.exp (-(b / 2) * (u - t) ^ 2)) := by
    simpa only [sub_eq_add_neg] using (integrable_exp_neg_mul_sq hhalf).comp_add_right (-t)
  have hyoung (v : ℝ) : B * |v| ≤ (b / 2) * v ^ 2 + B ^ 2 / (2 * b) := by
    have hs := sq_nonneg (b * |v| - B)
    rw [sub_sq, mul_pow, sq_abs] at hs
    have hc : b * (B ^ 2 / (2 * b)) = B ^ 2 / 2 := by field_simp
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith
  let C : ℝ := A * Real.exp (B * |t| + B ^ 2 / (2 * b))
  apply (hgauss.const_mul C).mono' ((by fun_prop : Continuous
    (fun u : ℝ => Real.exp (-b * (u - t) ^ 2) * F u)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro u
  have htri : |u| ≤ |u - t| + |t| := by
    simpa only [sub_add_cancel] using abs_add_le (u - t) t
  have he : -b * (u - t) ^ 2 + B * |u| ≤
      (B * |t| + B ^ 2 / (2 * b)) + -(b / 2) * (u - t) ^ 2 := by
    nlinarith [hyoung (u - t), mul_le_mul_of_nonneg_left htri hB]
  calc
    ‖Real.exp (-b * (u - t) ^ 2) * F u‖ =
        Real.exp (-b * (u - t) ^ 2) * ‖F u‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-b * (u - t) ^ 2) * (A * Real.exp (B * |u|)) :=
      mul_le_mul_of_nonneg_left (hbound u) (Real.exp_nonneg _)
    _ = A * Real.exp (-b * (u - t) ^ 2 + B * |u|) := by rw [Real.exp_add]; ring
    _ ≤ A * Real.exp ((B * |t| + B ^ 2 / (2 * b)) + -(b / 2) * (u - t) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA
    _ = C * Real.exp (-(b / 2) * (u - t) ^ 2) := by simp only [C, Real.exp_add]; ring

/-- Gaussian weighted sixth moments are integrable for every nonprincipal character. -/
theorem integrable_gaussian_weightedSixth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-b * (u - t) ^ 2) * weightedSixth q χ u) := by
  obtain ⟨A, hA, B, hB, hgrowth⟩ := exists_vertical_exponential_growth χ hχ
  apply integrable_gaussian_mul_of_exp_bound (continuous_weightedSixth χ)
    (A := A ^ 6) (B := 6 * B) (by positivity) (by positivity) hb ?_ t
  intro u
  have hs : ‖χ.LFunction (1 / 2 + I * u)‖ ≤ A * Real.exp (B * |u|) := by
    simpa using hgrowth (1 / 2 + I * u) (by norm_num) (by norm_num)
  calc
    ‖weightedSixth q χ u‖ = weightedSixth q χ u :=
      Real.norm_of_nonneg (weightedSixth_nonneg χ u)
    _ ≤ ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6 := weightedSixth_le_unweighted χ u
    _ ≤ (A * Real.exp (B * |u|)) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hs 6
    _ = A ^ 6 * Real.exp ((6 * B) * |u|) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

end DirichletWeylBound
