module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EuclideanRellich.L2Mass
open MeasureTheory
open scoped ENNReal
variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- L² mass identity valid for both the real value and complex-plane gradient coordinates. -/
theorem integral_sq_norm (f : Lp F 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) f
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq] using! h

theorem lintegral_sq_norm (f : Lp F 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), integral_sq_norm]

theorem memLp_of_mass_le {f : α → F} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) ≤ ENNReal.ofReal C) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hf.norm.pow 2)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem norm_le_of_mass_le {f : α → F} (hf : MemLp f 2 μ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) ≤ ENNReal.ofReal (C*r^2)) :
    ‖hf.toLp f‖ ≤ (C+1)*r := by
  have he : (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖hf.toLp f‖^2) := by
    rw [← lintegral_sq_norm (hf.toLp f)]
    apply lintegral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [he] at h
  have hs : ‖hf.toLp f‖^2 ≤ C*r^2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hp : C*r^2 ≤ ((C+1)*r)^2 := by nlinarith [sq_nonneg C, sq_nonneg r]
  nlinarith [norm_nonneg (hf.toLp f), mul_nonneg (by linarith : 0 ≤ C+1) hr]

end DirichletWeylBound.EuclideanRellich.L2Mass
