module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.L2BoundaryIdentification
open MeasureTheory Filter
open scoped Topology

/-- A genuine strong L² limit agrees a.e. with a pointwise limit of representatives; no integrability of the latter is assumed. -/
theorem ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℕ → Lp ℂ 2 μ) (G : Lp ℂ 2 μ) (U : ℕ → α → ℂ) (g : α → ℂ)
    (hF : Tendsto F atTop (𝓝 G)) (hU : ∀ n, (F n : α → ℂ) =ᵐ[μ] U n)
    (hg : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (g x))) :
    (G : α → ℂ) =ᵐ[μ] g := by
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hlim,ae_all_iff.mpr hU] with x hx hux
  apply tendsto_nhds_unique hx
  exact ((hg x).comp hns.tendsto_atTop).congr' (Eventually.of_forall (fun n => (hux (ns n)).symm))

end DirichletWeylBound.L2BoundaryIdentification
