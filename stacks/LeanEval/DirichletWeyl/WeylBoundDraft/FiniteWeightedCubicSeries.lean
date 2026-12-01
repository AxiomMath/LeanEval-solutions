module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteWeightedCubicSeries

/-- A finite weighted sum of absolutely convergent complex series is absolutely convergent. -/
lemma summable_norm {ι κ : Type*} (s : Finset ι) (w : ι → ℂ) (f : ι → κ → ℂ)
    (hf : ∀ i∈s,Summable (fun p => ‖f i p‖)) :
    Summable (fun p => ‖∑ i∈s,w i*f i p‖) := by
  have hh : Summable (fun p => ∑ i∈s,‖w i‖*‖f i p‖) :=
    (hasSum_sum (fun i hi => ((hf i hi).mul_left ‖w i‖).hasSum)).summable
  apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ hh
  intro p
  simpa only [norm_mul] using norm_sum_le s (fun i => w i*f i p)

/-- Absolute convergence justifies moving a finite weighted cubic identity through the series. -/
lemma sum_eq_four_tsum {ι κ : Type*} (s : Finset ι) (w z : ι → ℂ) (f : ι → κ → ℂ)
    (hf : ∀ i∈s,Summable (fun p => ‖f i p‖))
    (hz : ∀ i∈s,z i^3=4*∑'p,f i p) :
    (∑ i∈s,w i*z i^3)=4*∑'p,∑ i∈s,w i*f i p := by
  rw [Summable.tsum_finsetSum (fun i hi => (hf i hi).of_norm.mul_left (w i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hz i hi,tsum_mul_left]
  ring

end DirichletWeylBound.FiniteWeightedCubicSeries
