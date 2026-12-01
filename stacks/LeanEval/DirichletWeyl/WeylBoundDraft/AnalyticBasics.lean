module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

set_option maxSynthPendingDepth 3

@[expose] public section

/-! Basic regularity of the actual analytically continued Dirichlet L-function. -/
namespace Submission.AnalyticBasics

open Complex

theorem critical_ne_one (t : ℝ) : (1 / 2 + I * t : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem continuous_critical_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => χ.LFunction (1 / 2 + I * t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (χ.differentiableAt_LFunction _ (Or.inl (critical_ne_one t))).continuousAt.comp
    (f := fun u : ℝ => (1 / 2 : ℂ) + I * u)
    (by fun_prop : ContinuousAt (fun u : ℝ => (1 / 2 : ℂ) + I * u) t)

theorem continuous_critical_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * t)‖) :=
  (continuous_critical_LFunction χ).norm

theorem continuous_sixth_power {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6) :=
  (continuous_critical_norm χ).pow 6

theorem intervalIntegrable_sixth_power {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6)
      MeasureTheory.volume a b :=
  (continuous_sixth_power χ).intervalIntegrable a b

end Submission.AnalyticBasics
