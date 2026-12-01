module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ComplexIntegralHolomorphyOn
open Complex MeasureTheory Set Filter
open scoped Topology

/-- Holomorphy under an integral needs measurable slices only on its actual open parameter domain. -/
theorem analyticOnNhd_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℂ→α→ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀z∈D,AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐa ∂μ,DifferentiableOn ℂ (fun w => F w a) D)
    (hb : ∀K : Set ℂ,IsCompact K → K⊆D →
      ∃B : α→ℝ,Integrable B μ ∧ ∀ᵐa ∂μ,∀w∈K,‖F w a‖≤B a) :
    AnalyticOnNhd ℂ (fun w => ∫a,F w a ∂μ) D := by
  classical
  let H : ℂ→α→ℂ := fun z a => if z∈D then F z a else 0
  have hHm : ∀z,AEStronglyMeasurable (H z) μ := by
    intro z
    by_cases hz : z∈D
    · simpa only [H,ite_eq_left hz] using hF z hz
    · simp only [H,ite_eq_right hz];exact aestronglyMeasurable_const
  have hHd : ∀ᵐa ∂μ,DifferentiableOn ℂ (fun w => H w a) D := by
    filter_upwards [hd] with a ha z hz
    have he : (fun w => F w a)=ᶠ[𝓝 z](fun w => H w a) := by
      filter_upwards [hD.mem_nhds hz] with w hw
      simp only [H,ite_eq_left hw]
    exact ((ha.differentiableAt (hD.mem_nhds hz)).congr_of_eventuallyEq he.symm).differentiableWithinAt
  have hHb : ∀K : Set ℂ,IsCompact K → K⊆D →
      ∃B : α→ℝ,Integrable B μ ∧ ∀ᵐa ∂μ,∀w∈K,‖H w a‖≤B a := by
    intro K hK hsub
    obtain ⟨B,hB,hbB⟩ := hb K hK hsub
    refine ⟨B,hB,?_⟩
    filter_upwards [hbB] with a ha w hw
    simpa only [H,ite_eq_left (hsub hw)] using ha w hw
  have h := ComplexIntegralHolomorphy.analyticOnNhd_integral H hHm hD hHd hHb
  intro z hz
  apply (h z hz).congr
  filter_upwards [hD.mem_nhds hz] with w hw
  simp only [H,ite_eq_left hw]

end DirichletWeylBound.ComplexIntegralHolomorphyOn
