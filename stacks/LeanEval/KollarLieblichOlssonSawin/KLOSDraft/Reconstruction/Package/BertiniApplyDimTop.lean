module

public import Mathlib.Topology.KrullDimension

set_option maxSynthPendingDepth 3

/-!
# Two-step dimension drop

If a strictly monotone map `f : α → β` lands strictly below some `c`, which is strictly below some
`d`, then `krullDim α + 2 ≤ krullDim β`. Topological version: an inducing map `Y → X` whose image
lies in an irreducible closed `S ⊊ C ⊊ D` gives `dim Y + 2 ≤ dim X`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace Topology

namespace KLOS

theorem bertiniDim_krullDim_add_two_le {α β : Type*} [Preorder α] [Preorder β] (f : α → β)
    (hf : StrictMono f) (c d : β) (hfc : ∀ a, f a < c) (hcd : c < d) :
    krullDim α + 2 ≤ krullDim β := by
  rcases isEmpty_or_nonempty α with h | h
  · simp [krullDim_eq_bot]
  rw [krullDim_eq_iSup_height_of_nonempty]
  have key : (⨆ a : α, height a) + 2 ≤ height d := by
    rw [ENat.iSup_add]
    refine iSup_le fun a => ?_
    calc height a + 2 = height a + 1 + 1 := by rw [add_assoc]; rfl
      _ ≤ height (f a) + 1 + 1 := by
          gcongr; exact height_le_height_apply_of_strictMono f hf a
      _ ≤ height c + 1 := by gcongr; exact height_add_one_le (hfc a)
      _ ≤ height d := height_add_one_le hcd
  calc ((⨆ a : α, height a : ℕ∞) : WithBot ℕ∞) + 2 = (((⨆ a : α, height a) + 2 : ℕ∞) : WithBot ℕ∞) := by
        norm_cast
    _ ≤ height d := by exact_mod_cast key
    _ ≤ krullDim β := height_le_krullDim d

theorem bertiniDim_topologicalKrullDim_add_two_le {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : Y → X} (hg : IsInducing g) (S C D : IrreducibleCloseds X)
    (hS : Set.range g ⊆ S) (hSC : S < C) (hCD : C < D) :
    topologicalKrullDim Y + 2 ≤ topologicalKrullDim X :=
  bertiniDim_krullDim_add_two_le (IrreducibleCloseds.map g hg.continuous)
    (IrreducibleCloseds.map_strictMono_of_isInducing hg) C D
    (fun A => lt_of_le_of_lt (show closure (g '' A) ⊆ S from
      closure_minimal ((Set.image_subset_range _ _).trans hS) S.isClosed) hSC) hCD

end KLOS

end
