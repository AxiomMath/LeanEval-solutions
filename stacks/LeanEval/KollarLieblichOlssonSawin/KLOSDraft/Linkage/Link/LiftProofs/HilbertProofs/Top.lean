module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift

set_option maxSynthPendingDepth 3

/-!
# A proper closed subset of a curve is finite
-/

@[expose] public noncomputable section

open AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

open TopologicalSpace in
/-- Restriction of an irreducible closed subset of `X` contained in `C` to `C`. -/
def restrIC {X : Type*} [TopologicalSpace X] (C : Set X) (T : Set X) (hT : IsIrreducible T)
    (hc : IsClosed T) (hTC : T ⊆ C) : IrreducibleCloseds C :=
  ⟨Subtype.val ⁻¹' T, isIrreducible_preimage_subtypeVal hT hTC, hc.preimage continuous_subtype_val⟩

open TopologicalSpace in
lemma restrIC_lt {X : Type*} [TopologicalSpace X] (C T T' : Set X) (hT : IsIrreducible T)
    (hc : IsClosed T) (hT' : IsIrreducible T') (hc' : IsClosed T') (hTC : T ⊆ C) (hTC' : T' ⊆ C)
    (h : T ⊂ T') : restrIC C T hT hc hTC < restrIC C T' hT' hc' hTC' := by
  rw [← SetLike.coe_ssubset_coe]
  refine ⟨fun x hx => h.1 hx, fun hh => h.2 ?_⟩
  intro x hx
  have := Set.image_mono (f := Subtype.val) hh
  simp only [restrIC, IrreducibleCloseds.coe_mk, Subtype.image_preimage_coe] at this
  have h2 : x ∈ C ∩ T' := ⟨hTC' hx, hx⟩
  exact (this h2).2

lemma subsingleton_of_irreducible_lt {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    (C Y : Set X) (hdim : topologicalKrullDim C = 1) (hY : IsIrreducible Y) (hYc : IsClosed Y)
    (hYC : Y ⊆ C) (hne : Y ≠ C) (hC : IsClosed C ∧ IsIrreducible C) : Y.Subsingleton := by
  have hgen : IsGenericPoint hY.genericPoint Y := by
    simpa [hYc.closure_eq] using hY.isGenericPoint_genericPoint_closure
  intro a ha b hb
  have key : ∀ y ∈ Y, y = hY.genericPoint := by
    intro y hy
    by_contra hne'
    have hcl : closure {y} ⊆ Y := hYc.closure_subset_iff.2 (by simpa using hy)
    have hlt : closure {y} ≠ Y := by
      intro h
      exact hne' ((isGenericPoint_def.2 (by simpa using h) : IsGenericPoint y Y).eq hgen)
    have hss : closure {y} ⊂ Y := lt_of_le_of_ne hcl hlt
    have hYC' : Y ⊂ C := lt_of_le_of_ne hYC hne
    have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim C := by
      rw [topologicalKrullDim, Order.le_krullDim_iff]
      let A := restrIC C (closure {y}) isIrreducible_singleton.closure isClosed_closure (hcl.trans hYC)
      let B := restrIC C Y hY hYc hYC
      let D := restrIC C C hC.2 hC.1 le_rfl
      have hAB : A < B := restrIC_lt C _ _ _ _ _ _ _ _ hss
      have hBD : B < D := restrIC_lt C _ _ _ _ _ _ _ _ hYC'
      exact ⟨RelSeries.mk 2 ![A, B, D] (by intro i; fin_cases i <;> simpa), rfl⟩
    rw [hdim] at h2
    norm_num at h2
  rw [key a ha, key b hb]

/-- A proper closed subset of a closed irreducible set of (topological) dimension `1` in a noetherian
scheme is finite.  (Irreducible components of `S` are proper closed irreducible subsets of `C`, hence of
dimension `0`, hence singletons -- the generic point of an irreducible closed subset of a scheme -- and
there are finitely many components.) -/
theorem finite_of_proper_closed {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    (C S : Set X) (hC : IsClosed C ∧ IsIrreducible C) (hdim : topologicalKrullDim C = 1)
    (hS : IsClosed S) (hSC : S ⊆ C) (hne : S ≠ C) : S.Finite :=
  by
  haveI : IsNoetherian X := ⟨⟩
  obtain ⟨hCc, hCi⟩ := hC
  obtain ⟨T, hTf, hTc, hTi, hST⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  rw [hST]
  refine hTf.sUnion fun t ht => (subsingleton_of_irreducible_lt C t hdim (hTi t ht) (hTc t ht) ?_ ?_ ⟨hCc, hCi⟩).finite
  · exact (Set.subset_sUnion_of_mem ht).trans (hST ▸ hSC)
  · rintro rfl
    exact hne (le_antisymm hSC (hST ▸ Set.subset_sUnion_of_mem ht))

end KLOS.Link.Lift.HP

end
