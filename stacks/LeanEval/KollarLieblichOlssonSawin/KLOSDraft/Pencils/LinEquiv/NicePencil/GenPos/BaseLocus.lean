module

public import StacksFrontier.Topology.Dimension.MaximalPointDrop

set_option maxSynthPendingDepth 3

/-!
# Topological dimension count: a proper closed subset of an irreducible base locus
-/

@[expose] public noncomputable section

open TopologicalSpace Set

namespace KLOS.NicePencil.GenPos

theorem dim_closure_add_two_le {X : Type*} [TopologicalSpace X] {B Y : Set X} {b : X} {d : ℕ}
    (hB : IsIrreducible B) (hBcl : IsClosed B)
    (hBd : topologicalKrullDim B = ((d - 1 : ℕ) : WithBot ℕ∞)) (hd : 2 ≤ d)
    (hYcl : IsClosed Y) (hBY : ¬ B ⊆ Y) (hbB : b ∈ B) (hbY : b ∈ Y)
    (hYd : topologicalKrullDim Y = (d : WithBot ℕ∞)) :
    topologicalKrullDim (closure ({b} : Set X)) + 2 ≤ topologicalKrullDim Y := by
  obtain ⟨-, h⟩ := topologicalKrullDim_inter_le_pred_of_not_subset hB hYcl hBY ⟨b, hbB, hbY⟩
    (n := d - 1) hBd.le
  have hsub : closure ({b} : Set X) ⊆ B ∩ Y :=
    (hBcl.inter hYcl).closure_subset_iff.2 (singleton_subset_iff.2 ⟨hbB, hbY⟩)
  have hle : topologicalKrullDim (closure ({b} : Set X)) ≤ topologicalKrullDim ↥(B ∩ Y) :=
    (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  have h2 := hle.trans h
  rw [hYd]
  calc topologicalKrullDim (closure ({b} : Set X)) + 2 ≤ ((d - 1 - 1 : ℕ) : WithBot ℕ∞) + 2 := by
        gcongr
    _ = (d : WithBot ℕ∞) := by
        have : d - 1 - 1 + 2 = d := by omega
        rw [← this]; push_cast; norm_cast

end KLOS.NicePencil.GenPos

end
