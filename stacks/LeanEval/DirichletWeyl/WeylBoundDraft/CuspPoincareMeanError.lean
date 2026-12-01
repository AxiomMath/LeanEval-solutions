module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IntervalPoincare
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspPoincareMeanError
open MeasureTheory (volume)
open intervalIntegral

/-- A quantitative triangle inequality for the actual squared complex norm. -/
theorem norm_sq_add (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_add_le z w
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have hzw := norm_nonneg (z + w)
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- The interval estimate keeps the actual horizontal mean as an explicit error term.
It applies to arbitrary smooth approximants, without imposing a zero-mode condition on them. -/
theorem mean_error {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2) ≤
      8 * (∫ x in (0:ℝ)..1, ‖deriv f x‖ ^ 2) +
        2 * ‖∫ x in (0:ℝ)..1, f x‖ ^ 2 := by
  let m : ℂ := ∫ x in (0:ℝ)..1, f x
  let g : ℝ → ℂ := fun x => f x - m
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_const
  have hmean : (∫ x in (0:ℝ)..1, g x) = 0 := by
    rw [show g = fun x => f x - m from rfl,
      integral_sub (hf.continuous.intervalIntegrable 0 1) intervalIntegrable_const,
      integral_const]
    simp [m]
  have hd : deriv g = deriv f := by
    funext x
    exact deriv_sub_const m
  have hp := IntervalPoincare.zero_mean hg hmean
  rw [hd] at hp
  have hgi : IntervalIntegrable (fun x => 2 * ‖g x‖ ^ 2) volume 0 1 := by
    simpa only [Pi.pow_apply] using (((hg.continuous.norm.pow 2).const_mul 2).intervalIntegrable 0 1)
  have hle : (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2) ≤
      ∫ x in (0:ℝ)..1, 2 * ‖g x‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
    apply integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((hf.continuous.norm.pow 2).intervalIntegrable 0 1)
      ((((hg.continuous.norm.pow 2).const_mul 2).add continuous_const).intervalIntegrable 0 1)
    intro x hx
    simpa only [g, sub_add_cancel, Pi.pow_apply, Pi.add_apply] using norm_sq_add (f x - m) m
  rw [integral_add hgi
    intervalIntegrable_const, integral_const_mul, integral_const] at hle
  simp only [sub_zero, one_smul] at hle
  dsimp only [m] at hle
  linarith

end DirichletWeylBound.CuspPoincareMeanError
