module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

set_option maxSynthPendingDepth 3

/-!
# Helpers for `RatioData.surj`

* `isClosed_singleton_of_finite_closed`: points of a finite closed subset of a Jacobson space are
  closed.
* `eq_univ_of_connected_compl_finite`: a closed subset `R` of a connected space containing the
  complement of a finite set `B` of closed points (with `Bᶜ` nonempty) is everything.
-/

@[expose] public section

open AlgebraicGeometry

namespace KLOS.Ji.GC

/-- Points of a finite closed subset of a Jacobson space are closed. -/
theorem isClosed_singleton_of_finite_closed {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {B : Set X} (hB : IsClosed B) (hfin : B.Finite) : ∀ x ∈ B, IsClosed ({x} : Set X) := by
  intro x hx
  have hC : IsClosed (closure ({x} : Set X)) := isClosed_closure
  have h1 := JacobsonSpace.closure_inter_closedPoints hC
  have hsub : closure ({x} : Set X) ⊆ B :=
    hB.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx)
  have hfin2 : (closure ({x} : Set X) ∩ closedPoints X).Finite :=
    hfin.subset (Set.inter_subset_left.trans hsub)
  have hclo : IsClosed (closure ({x} : Set X) ∩ closedPoints X) := by
    have : closure ({x} : Set X) ∩ closedPoints X =
        ⋃ y ∈ closure ({x} : Set X) ∩ closedPoints X, ({y} : Set X) := by
      ext y; simp
    rw [this]
    exact hfin2.isClosed_biUnion fun y hy => hy.2
  rw [hclo.closure_eq] at h1
  have : x ∈ closure ({x} : Set X) := subset_closure rfl
  rw [← h1] at this
  exact this.2

/-- A closed subset of a connected space containing the complement of a finite set of closed
points, whose complement is nonempty, is everything. -/
theorem eq_univ_of_connected_compl_finite {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    {R B : Set T} (hR : IsClosed R) (hfin : B.Finite) (hBc : ∀ b ∈ B, IsClosed ({b} : Set T))
    (hRB : Bᶜ ⊆ R) (hne : Bᶜ.Nonempty) : R = Set.univ := by
  have hS : Rᶜ ⊆ B := by
    intro x hx
    by_contra h
    exact hx (hRB h)
  have hclosed : IsClosed Rᶜ := by
    have : Rᶜ = ⋃ y ∈ Rᶜ, ({y} : Set T) := by ext y; simp
    rw [this]
    exact (hfin.subset hS).isClosed_biUnion fun y hy => hBc y (hS hy)
  have hclopen : IsClopen Rᶜ := ⟨hclosed, hR.isOpen_compl⟩
  rcases isClopen_iff.1 hclopen with h | h
  · simpa using h
  · obtain ⟨x, hx⟩ := hne
    have : x ∈ Rᶜ := by rw [h]; trivial
    exact absurd (hRB hx) this

end KLOS.Ji.GC
