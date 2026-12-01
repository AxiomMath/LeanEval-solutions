module

public import Mathlib.Topology.KrullDimension

set_option maxSynthPendingDepth 3

/-!
# A proper closed subset of an irreducible space of dimension `≤ 1` has dimension `≤ 0`
-/

@[expose] public noncomputable section

open TopologicalSpace Order

namespace KLOS.Gen

theorem topologicalKrullDim_le_zero_of_ssubset {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    (D : Set T) (hD : IsClosed D) (hne : D ≠ Set.univ) (h : topologicalKrullDim T ≤ 1) :
    topologicalKrullDim D ≤ 0 := by
  unfold topologicalKrullDim at *
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  by_contra hp
  have hlen : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · simp [h0] at hp
    · exact h0
  -- the image of an irreducible closed subset of `D` in `T`
  let ι : IrreducibleCloseds D → IrreducibleCloseds T := fun S =>
    ⟨Subtype.val '' (S : Set D), S.isIrreducible.image _ continuous_subtype_val.continuousOn,
      hD.isClosedEmbedding_subtypeVal.isClosedMap _ S.isClosed⟩
  have hι : StrictMono ι := by
    intro S S' hS
    refine lt_of_le_of_ne (Set.image_mono hS.le) fun h0 => hS.ne ?_
    exact IrreducibleCloseds.ext ((Set.image_injective.2 Subtype.val_injective)
      (congrArg (fun x : IrreducibleCloseds T => (x : Set T)) h0))
  let a := p ⟨0, by omega⟩
  let b := p ⟨1, by omega⟩
  have hab : a < b := p.step ⟨0, by omega⟩
  let top : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hbt : ι b < top := by
    show Subtype.val '' (b : Set D) ⊂ Set.univ
    refine lt_of_le_of_ne (Set.subset_univ _) fun h0 => hne ?_
    apply Set.eq_univ_of_univ_subset
    rw [← h0]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let q : LTSeries (IrreducibleCloseds T) :=
    { length := 2
      toFun := ![ι a, ι b, top]
      step := fun i => by
        fin_cases i
        · exact hι hab
        · exact hbt }
  have h2 := LTSeries.length_le_krullDim q
  have h3 := h2.trans h
  have h4 : ((2 : ℕ) : WithBot ℕ∞) ≤ 1 := h3
  exact absurd h4 (by norm_cast)

end KLOS.Gen

end
