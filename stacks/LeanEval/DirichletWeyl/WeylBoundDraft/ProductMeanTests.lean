module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductMeanTests
open MeasureTheory
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Testing a horizontal mean on a measurable vertical set is a bounded L² functional. -/
def test (s : Set β) (hs : MeasurableSet s) : Lp ℂ 2 (μ.prod ν) →L[ℂ] ℂ :=
  innerSL ℂ (indicatorConstLp 2 (measurable_snd hs) (measure_ne_top _ _) (1:ℂ))

/-- Exact identification with the actual iterated Bochner integral. -/
theorem test_apply (s : Set β) (hs : MeasurableSet s) (f : Lp ℂ 2 (μ.prod ν)) :
    test μ ν s hs f = ∫ y in s, ∫ x, f (x,y) ∂μ ∂ν := by
  have hf : Integrable (fun p => f p) (μ.prod ν) := MemLp.integrable (by norm_num) (Lp.memLp f)
  rw [test,innerSL_apply_apply,L2.inner_def]
  calc
    _ = ∫ p : α × β, (Prod.snd ⁻¹' s).indicator (fun p => f p) p ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := (2:ℝ≥0∞)) (μ := μ.prod ν)
        (hs := measurable_snd hs) (hμs := measure_ne_top _ _) (c := (1:ℂ))] with p hp
      rw [hp]
      by_cases hy : p.2 ∈ s
      · simp only [Set.mem_preimage,hy,Set.indicator_of_mem]
        simp
      · simp only [Set.mem_preimage,hy,not_false_eq_true,Set.indicator_of_notMem,inner_zero_left]
    _ = _ := by
      rw [integral_prod_symm _ (hf.indicator (measurable_snd hs)),← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ s
      · simp [hy]
      · simp [hy]

/-- Local L² gives genuinely integrable horizontal slices at almost every height. -/
theorem slices_integrable (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ :=
  (MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f)).prod_left_ae

/-- The common kernel of the bounded tests is exactly a.e. vanishing of the horizontal mean. -/
theorem mean_zero_iff (f : Lp ℂ 2 (μ.prod ν)) :
    (∀ᵐ y ∂ν, (∫ x, f (x,y) ∂μ) = 0) ↔ ∀ s, ∀ hs : MeasurableSet s, test μ ν s hs f = 0 := by
  constructor
  · intro h s hs
    rw [test_apply]
    exact integral_eq_zero_of_ae (h.filter_mono (ae_mono Measure.restrict_le_self))
  · intro h
    have hf : Integrable (fun p => f p) (μ.prod ν) := MemLp.integrable (by norm_num) (Lp.memLp f)
    exact hf.integral_prod_right.ae_eq_zero_of_forall_setIntegral_eq_zero
      (fun s hs _ => (test_apply μ ν s hs f).symm.trans (h s hs))

end DirichletWeylBound.ProductMeanTests
