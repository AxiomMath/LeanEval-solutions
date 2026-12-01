module
import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GradientClosability
open Filter
open scoped Topology

/-- Green's identity closes the genuine gradient graph at zero. No spectral theorem is used. -/
theorem tendsto_zero_of_green {S H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (value lap : S → H) (gradient : S → K)
    (green : ∀ a b, inner ℂ (gradient a) (gradient b) = inner ℂ (value a) (lap b))
    (s : ℕ → S) (hv : Tendsto (fun n => value (s n)) atTop (𝓝 0))
    (hg : CauchySeq (fun n => gradient (s n))) :
    Tendsto (fun n => gradient (s n)) atTop (𝓝 0) := by
  obtain ⟨g, hlim⟩ := cauchySeq_tendsto_of_complete hg
  have hz (m : ℕ) : inner ℂ g (gradient (s m)) = 0 := by
    have h1 := hlim.inner tendsto_const_nhds (𝕜 := ℂ) (y := gradient (s m))
    have h2 := hv.inner tendsto_const_nhds (𝕜 := ℂ) (y := lap (s m))
    simp only [inner_zero_left] at h2
    simp_rw [← green] at h2
    exact tendsto_nhds_unique h1 h2
  have hi := tendsto_const_nhds.inner hlim (𝕜 := ℂ) (x := g)
  simp_rw [hz] at hi
  have he : inner ℂ g g = 0 := tendsto_nhds_unique hi tendsto_const_nhds
  have hzero : g = 0 := (inner_self_eq_zero).mp he
  simpa only [hzero] using hlim

end DirichletWeylBound.GradientClosability
