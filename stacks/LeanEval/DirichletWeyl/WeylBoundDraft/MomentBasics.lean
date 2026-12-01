module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentDefinitions
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnalyticBasics
public import LeanEval.DirichletWeyl.WeylBoundDraft.Conjugation
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex MeasureTheory

theorem eisensteinWeight_nonneg (u : ℝ) : 0 ≤ eisensteinWeight u := by
  unfold eisensteinWeight
  positivity

theorem eisensteinWeight_le_one (u : ℝ) : eisensteinWeight u ≤ 1 := by
  unfold eisensteinWeight
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_left zero_le_one

theorem eisensteinWeight_neg (u : ℝ) : eisensteinWeight (-u) = eisensteinWeight u := by
  simp [eisensteinWeight]

theorem continuous_eisensteinWeight : Continuous eisensteinWeight := by
  unfold eisensteinWeight
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    (fun x => by positivity)

theorem weightedSixth_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) : 0 ≤ weightedSixth q χ u :=
  mul_nonneg (eisensteinWeight_nonneg u) (pow_nonneg (norm_nonneg _) _)

theorem weightedSixth_le_unweighted {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) :
    weightedSixth q χ u ≤ ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6 := by
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (eisensteinWeight_le_one u)

theorem continuous_weightedSixth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Continuous (weightedSixth q χ) :=
  continuous_eisensteinWeight.mul (Submission.AnalyticBasics.continuous_sixth_power χ)

theorem intervalIntegrable_weightedSixth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (weightedSixth q χ) volume a b :=
  (continuous_weightedSixth χ).intervalIntegrable a b

theorem weightedSixth_neg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) :
    weightedSixth q χ (-u) = weightedSixth q χ⁻¹ u := by
  simpa only [weightedSixth, eisensteinWeight_neg, Complex.ofReal_neg] using
    congrArg (fun v : ℝ => eisensteinWeight u * v ^ 6) (norm_LFunction_neg_height χ u)

theorem negative_interval_weightedSixth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    (∫ u in -b..-a, weightedSixth q χ u) = ∫ u in a..b, weightedSixth q χ⁻¹ u := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [weightedSixth_neg]

theorem gaussianSixthMoment_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ gaussianSixthMoment q χ t := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (Real.exp_nonneg _) (weightedSixth_nonneg χ u)

end DirichletWeylBound
