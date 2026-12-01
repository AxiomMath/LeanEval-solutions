module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.RealL2Mass
open MeasureTheory
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_sq_norm (f : Lp ℝ 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq f
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq] using h

theorem lintegral_sq_norm (f : Lp ℝ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), integral_sq_norm]

end DirichletWeylBound.RealL2Mass
