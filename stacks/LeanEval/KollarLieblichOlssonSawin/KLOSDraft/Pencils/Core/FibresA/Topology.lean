module

public import Mathlib.Topology.Connected.Clopen

set_option maxSynthPendingDepth 3

/-!
# A topological lemma on connected components of a union of two closed sets
-/

@[expose] public noncomputable section

namespace KLOS.Pencils

theorem connectedComponentIn_subset_left {Y : Type*} [TopologicalSpace Y] (P Q B : Set Y)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∩ Q ⊆ B) {a : Y} (ha : a ∈ P) (haB : a ∉ B) :
    connectedComponentIn ((P ∪ Q) \ B) a ⊆ P := by
  set S := (P ∪ Q) \ B with hS
  have haS : a ∈ S := ⟨Or.inl ha, haB⟩
  have hC : IsPreconnected (connectedComponentIn S a) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn S a ⊆ S := connectedComponentIn_subset _ _
  have haC : a ∈ connectedComponentIn S a := mem_connectedComponentIn haS
  rw [isPreconnected_iff_subset_of_disjoint] at hC
  have key := hC Qᶜ Pᶜ hQ.isOpen_compl hP.isOpen_compl ?_ ?_
  · rcases key with h | h
    · intro c hc
      have hcS := hsub hc
      by_contra hcP
      exact (h hc) (hcS.1.resolve_left hcP)
    · exact absurd ha (h haC)
  · intro c hc
    have hcS := hsub hc
    rcases hcS.1 with h | h
    · left
      intro hcQ
      exact hcS.2 (hPQ ⟨h, hcQ⟩)
    · by_cases hcP : c ∈ P
      · left; intro hcQ; exact hcS.2 (hPQ ⟨hcP, hcQ⟩)
      · right; exact hcP
  · apply Set.eq_empty_iff_forall_notMem.2
    intro c ⟨hc, hc1, hc2⟩
    have hcS := hsub hc
    rcases hcS.1 with h | h
    · exact hc2 h
    · exact hc1 h

end KLOS.Pencils

end
