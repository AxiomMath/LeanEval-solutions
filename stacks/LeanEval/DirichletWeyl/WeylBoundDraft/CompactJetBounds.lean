module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.CompactJetBounds
open Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite list of genuine derivatives of one fixed smooth map is uniformly bounded on a compact set. -/
theorem exists_jet_bound {g : E → F} (hg : ContDiff ℝ ∞ g)
    {L : Set E} (hL : IsCompact L) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ j g x‖ ≤ D := by
  have hc : Continuous (fun x : E => ∑ j ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ j g x‖) :=
    continuous_finsetSum _ (fun j _ => (hg.continuous_iteratedFDeriv (by simp)).norm)
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro j hj x hx
  calc
    _ ≤ ∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i g x‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i g x‖| := le_abs_self _
    _ ≤ C := hC x hx
    _ ≤ _ := le_max_left _ _

/-- Genuine derivative bounds on a closed support box extend to all points, since the derivatives vanish outside it. -/
theorem jet_bound_global {f : E → F} {L : Set E} (hL : IsClosed L)
    (hs : Function.support f ⊆ L) {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (hb : ∀ j ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  intro j hj x
  by_cases hx : x ∈ L
  · exact hb j hj x hx
  · have hz : iteratedFDeriv ℝ j f x = 0 := by
      by_contra hn
      exact hx ((closure_minimal hs hL) (support_iteratedFDeriv_subset j hn))
    simpa only [hz,norm_zero] using hB

end DirichletWeylBound.CompactJetBounds
