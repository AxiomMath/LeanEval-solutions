module

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductMeanL2
open MeasureTheory
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

/-- The actual horizontal Bochner mean, with no regularity assumption. -/
@[expose] def mean (f : α × β → ℂ) (y : β) : ℂ := ∫ x, f (x,y) ∂μ

/-- Jensen's inequality for the squared complex norm on a probability space. -/
theorem mean_sq_le {f : α → ℂ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  exact ((convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))).pow
    (fun x _ => norm_nonneg x) 2).map_integral_le
      ((continuous_norm.pow 2).continuousOn) isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hf hf2

/-- The actual mean squared mass is bounded by the original product squared mass. -/
theorem mass_le (f : Lp ℂ 2 (μ.prod ν)) :
    (∫⁻ y, ENNReal.ofReal (‖mean μ f y‖ ^ 2) ∂ν) ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
  have hf : Integrable (fun p => f p) (μ.prod ν) :=
    MemLp.integrable (by norm_num) (Lp.memLp f)
  have hf2 : Integrable (fun p => ‖f p‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [← L2MassControl.lintegral_sq_norm f,
    lintegral_prod_symm' _ (((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_mono_ae
  filter_upwards [hf.prod_left_ae, hf2.prod_left_ae] with y hy hy2
  rw [← ofReal_integral_eq_lintegral_ofReal hy2
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (mean_sq_le μ hy hy2)

/-- Partial averaging is genuinely L², including measurable representatives. -/
theorem memLp_mean (f : Lp ℂ 2 (μ.prod ν)) : MemLp (mean μ f) 2 ν := by
  have hf : Integrable (fun p => f p) (μ.prod ν) :=
    MemLp.integrable (by norm_num) (Lp.memLp f)
  exact L2MassControl.memLp_of_mass_le hf.integral_prod_right.aestronglyMeasurable
    (mass_le μ ν f)

/-- Partial integration preserves a.e. equality on the product. -/
theorem mean_congr {f g : α × β → ℂ} (h : f =ᵐ[μ.prod ν] g) :
    mean μ f =ᵐ[ν] mean μ g := by
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)] with y hy
  exact integral_congr_ae hy

/-- The actual partial mean defines a complex linear map on the product Hilbert space. -/
def linear : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_mean μ ν f).toLp _
  map_add' f g := by
    apply Lp.ext
    have hf : Integrable (fun p => f p) (μ.prod ν) := MemLp.integrable (by norm_num) (Lp.memLp f)
    have hg : Integrable (fun p => g p) (μ.prod ν) := MemLp.integrable (by norm_num) (Lp.memLp g)
    filter_upwards [(memLp_mean μ ν (f+g)).coeFn_toLp,
      (memLp_mean μ ν f).coeFn_toLp, (memLp_mean μ ν g).coeFn_toLp,
      Lp.coeFn_add ((memLp_mean μ ν f).toLp _) ((memLp_mean μ ν g).toLp _),
      mean_congr μ ν (Lp.coeFn_add f g), hf.prod_left_ae, hg.prod_left_ae] with y hfg hff hgg hadd he hfi hgi
    rw [hfg, hadd, Pi.add_apply, hff, hgg, he]
    exact integral_add hfi hgi
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_mean μ ν (c • f)).coeFn_toLp,
      (memLp_mean μ ν f).coeFn_toLp, Lp.coeFn_smul c ((memLp_mean μ ν f).toLp _),
      mean_congr μ ν (Lp.coeFn_smul c f)] with y hcf hf hsmul he
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, Pi.smul_apply, hf, he]
    exact integral_smul c _

/-- Averaging is a contraction in the actual L² norm. -/
theorem norm_linear_le (f : Lp ℂ 2 (μ.prod ν)) : ‖linear μ ν f‖ ≤ ‖f‖ := by
  have he : (∫⁻ y, ENNReal.ofReal (‖mean μ f y‖ ^ 2) ∂ν) =
      ENNReal.ofReal (‖linear μ ν f‖ ^ 2) := by
    rw [← L2MassControl.lintegral_sq_norm (linear μ ν f)]
    apply lintegral_congr_ae
    filter_upwards [(memLp_mean μ ν f).coeFn_toLp] with y hy
    rw [show linear μ ν f y = mean μ f y from hy]
  have h := mass_le μ ν f
  rw [he] at h
  have hh : ‖linear μ ν f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖f‖)).mp h
  nlinarith [norm_nonneg f, norm_nonneg (linear μ ν f)]

/-- Bounded averaging used to pass genuine local means through L² graph approximation. -/
def averaging : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
  (linear μ ν).mkContinuous 1 (fun f => by simpa using norm_linear_le μ ν f)

 theorem averaging_ae (f : Lp ℂ 2 (μ.prod ν)) :
    averaging μ ν f =ᵐ[ν] mean μ f := (memLp_mean μ ν f).coeFn_toLp

end DirichletWeylBound.ProductMeanL2
