module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory
namespace DirichletWeylBound.JointFiberMass

/-- Genuine product integrability and mass follow from integrable fiber masses with an integrable
majorant. No common compact support in either coordinate is required. -/
theorem bound {α β : Type*}[MeasurableSpace α][MeasurableSpace β]
    {μ : Measure α}{ν : Measure β}[SFinite μ][SFinite ν]
    {W : α×β→ℝ}(hW : AEStronglyMeasurable W (μ.prod ν))(hW0 : ∀p,0≤W p)
    {B : β→ℝ}(hB : Integrable B ν)
    (hi : ∀y,Integrable (fun x=>W (x,y)) μ)
    (hm : ∀y,(∫x,W (x,y) ∂μ)≤B y) :
    Integrable W (μ.prod ν) ∧ (∫p,W p ∂μ.prod ν)≤∫y,B y ∂ν := by
  have he (y : β) : (∫x,‖W (x,y)‖ ∂μ)=(∫x,W (x,y) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact Real.norm_of_nonneg (hW0 (x,y))
  have hmi : Integrable (fun y=>∫x,‖W (x,y)‖ ∂μ) ν :=
    hB.mono' hW.norm.prod_swap.integral_prod_right'
      (Filter.Eventually.of_forall (fun y=>by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),he]
        exact hm y))
  have h : Integrable W (μ.prod ν) := (integrable_prod_iff' hW).mpr
    ⟨Filter.Eventually.of_forall hi,hmi⟩
  exact ⟨h,(integral_prod_symm W h).trans_le (integral_mono h.integral_prod_right hB hm)⟩

end DirichletWeylBound.JointFiberMass
