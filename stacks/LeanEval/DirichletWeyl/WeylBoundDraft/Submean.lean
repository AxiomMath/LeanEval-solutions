module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.MeanValue

set_option maxSynthPendingDepth 3

@[expose] public section

/-! Circle submean bounds for the genuine continued L-function. -/
namespace Submission.AnalyticBasics

open Complex Metric

theorem norm_circleAverage_le (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    ‖Real.circleAverage f c r‖ ≤ Real.circleAverage (fun z => ‖f z‖) c r := by
  simp only [Real.circleAverage_def, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)

theorem norm_pow_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DiffContOnCl ℂ f (ball c |r|)) (n : ℕ) :
    ‖f c‖ ^ n ≤ Real.circleAverage (fun z => ‖f z‖ ^ n) c r := by
  have hfn : DiffContOnCl ℂ (fun z => f z ^ n) (ball c |r|) :=
    ⟨hf.1.pow n, hf.2.pow n⟩
  calc
    ‖f c‖ ^ n = ‖f c ^ n‖ := (norm_pow _ _).symm
    _ = ‖Real.circleAverage (fun z => f z ^ n) c r‖ := by rw [hfn.circleAverage]
    _ ≤ Real.circleAverage (fun z => ‖f z ^ n‖) c r := norm_circleAverage_le _ _ _
    _ = Real.circleAverage (fun z => ‖f z‖ ^ n) c r := by simp only [norm_pow]

theorem LFunction_diffContOnCl {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hpole : (1 : ℂ) ∉ closedBall c r) :
    DiffContOnCl ℂ χ.LFunction (ball c r) := by
  have hd : ∀ z ∈ closedBall c r, DifferentiableAt ℂ χ.LFunction z := by
    intro z hz
    apply χ.differentiableAt_LFunction
    exact Or.inl (fun h => hpole (h ▸ hz))
  constructor
  · intro z hz
    exact (hd z (ball_subset_closedBall hz)).differentiableWithinAt
  · rw [closure_ball c hr.ne']
    intro z hz
    exact (hd z hz).continuousAt.continuousWithinAt

theorem critical_sixth_power_le_circleAverage {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {r : ℝ} (hr : 0 < r) (hrhalf : r < 1 / 2) :
    ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
      Real.circleAverage (fun z => ‖χ.LFunction z‖ ^ 6) (1 / 2 + I * t) r := by
  apply norm_pow_le_circleAverage
  rw [abs_of_pos hr]
  apply LFunction_diffContOnCl χ hr
  intro h
  have hdist : ‖(1 : ℂ) - (1 / 2 + I * t)‖ ≤ r := by
    simpa only [mem_closedBall, dist_eq_norm] using h
  have hre := Complex.abs_re_le_norm ((1 : ℂ) - (1 / 2 + I * t))
  norm_num at hre
  linarith

end Submission.AnalyticBasics
