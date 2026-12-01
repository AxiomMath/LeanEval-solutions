module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocallyFiniteDerivatives
open Filter
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A common neighborhood with a finite active set justifies the actual sum locally. -/
theorem tsum_eventually_eq_sum {f : ι → E → F} {x : E} {s : Finset ι}
    (hs : ∀ᶠ y in 𝓝 x, ∀ i ∉ s, f i y = 0) :
    (fun y => ∑' i, f i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ s, f i y) := by
  filter_upwards [hs] with y hy
  exact tsum_eq_sum hy

/-- Smoothness of a locally finite sum is genuinely local finite-sum calculus. -/
theorem contDiffAt_tsum {f : ι → E → F} {x : E} {k : WithTop ℕ∞}
    (hf : ∀ i, ContDiffAt ℝ k (f i) x)
    (hloc : ∃ s : Finset ι, ∀ᶠ y in 𝓝 x, ∀ i ∉ s, f i y = 0) :
    ContDiffAt ℝ k (fun y => ∑' i, f i y) x := by
  obtain ⟨s, hs⟩ := hloc
  exact (ContDiffAt.sum (fun i _ => hf i)).congr_of_eventuallyEq
    (tsum_eventually_eq_sum hs)

/-- Every order of the actual Fréchet derivative commutes with a locally finite sum. -/
theorem iteratedFDeriv_tsum {f : ι → E → F} {x : E} (n : ℕ)
    (hf : ∀ i, ContDiffAt ℝ n (f i) x)
    (hloc : ∃ s : Finset ι, ∀ᶠ y in 𝓝 x, ∀ i ∉ s, f i y = 0) :
    iteratedFDeriv ℝ n (fun y => ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ n (f i) x := by
  obtain ⟨s, hs⟩ := hloc
  rw [((tsum_eventually_eq_sum hs).iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun i _ => hf i)]
  symm
  apply tsum_eq_sum
  intro i hi
  have hz : f i =ᶠ[𝓝 x] fun _ => 0 := hs.mono (fun _ h => h i hi)
  rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
  simp

end DirichletWeylBound.LocallyFiniteDerivatives
