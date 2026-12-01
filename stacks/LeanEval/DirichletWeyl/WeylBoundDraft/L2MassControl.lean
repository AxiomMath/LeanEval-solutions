module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.L2MassControl
open MeasureTheory
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The actual L² norm is exactly the integral of the squared pointwise norm. -/
theorem integral_sq_norm (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  rw [L2.inner_def,← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at h
  simpa only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re] using h

/-- The nonnegative mass identity, without any implicit finite-integral convention. -/
theorem lintegral_sq_norm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),integral_sq_norm]

/-- A finite actual squared-mass bound supplies L² membership. -/
theorem memLp_of_mass_le {F : α → ℂ} (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂μ) ≤ ENNReal.ofReal C) : MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hF).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hF.norm.pow 2)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Polynomial norm bound from the squared mass, avoiding a choice of square-root constant. -/
theorem norm_le_of_mass_le {F : α → ℂ} (hF : MemLp F 2 μ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂μ) ≤ ENNReal.ofReal (C*r^2)) :
    ‖hF.toLp F‖ ≤ (C+1)*r := by
  have he : (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂μ) = ENNReal.ofReal (‖hF.toLp F‖^2) := by
    rw [← lintegral_sq_norm (hF.toLp F)]
    apply lintegral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  rw [he] at h
  have hs : ‖hF.toLp F‖^2 ≤ C*r^2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hp : C*r^2 ≤ ((C+1)*r)^2 := by nlinarith [sq_nonneg C,sq_nonneg r]
  nlinarith [norm_nonneg (hF.toLp F),mul_nonneg (by linarith : 0 ≤ C+1) hr]

end DirichletWeylBound.L2MassControl
