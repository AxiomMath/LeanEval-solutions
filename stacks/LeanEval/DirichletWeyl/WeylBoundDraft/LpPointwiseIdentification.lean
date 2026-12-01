module
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LpPointwiseIdentification
open MeasureTheory Filter
open scoped ENNReal Topology

/-- A genuine L² limit agrees almost everywhere with any a.e. pointwise limit of the same sequence. -/
theorem ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℂ} {f g : α → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hL : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) : f =ᵐ[μ] g := by
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, (hF n).toLp (F n) x = F n x := ae_all_iff.mpr (fun n => (hF n).coeFn_toLp)
  filter_upwards [hlim,hall,hf.coeFn_toLp,hpoint] with x hx hfx hf0 hpx
  have hh : Tendsto (fun n => F (ns n) x) atTop (𝓝 (f x)) := by
    simpa only [hfx,hf0] using hx
  exact tendsto_nhds_unique hh (hpx.comp hns.tendsto_atTop)

end DirichletWeylBound.LpPointwiseIdentification
