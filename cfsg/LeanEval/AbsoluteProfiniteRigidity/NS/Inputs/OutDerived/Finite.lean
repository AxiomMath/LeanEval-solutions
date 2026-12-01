module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Leaves
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingOutsideSix
public import CFSG.RankThree.PartOne.TCB.SchreierFinal
public import CFSG.Assembly.InCatalogConverse

/-! # Proofs of the `Alt` and finite-part leaves (worker c) -/

public section

namespace NikolovSegal.OutDerived

open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

theorem derivedSeries_one_eq_bot_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) :
    derivedSeries G 1 = ⊥ := by
  rw [derivedSeries_one, eq_bot_iff, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  simp [commutatorElement_def, h a b]

theorem dl_alternating_proof {n : ℕ} (hn : n = 5 ∨ 7 ≤ n) : DL (alternatingGroup (Fin n)) 1 := by
  have hs := CFSG.ComponentClassification.CatalogueSchreierAlternating.signQuotientOuterHom_surjective hn
  let e := CFSG.ComponentClassification.CatalogueSchreierAlternating.signQuotientEquivalence
    (n := n) (by omega)
  have hQ : derivedSeries (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) 1 = ⊥ :=
    derivedSeries_one_eq_bot_of_comm fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])
  unfold DL
  rw [← map_derivedSeries_eq hs, hQ, Subgroup.map_bot]

/-- A finite simple group in the catalogue has `DL` for some depth. -/
theorem exists_dl_of_inCatalog (X : Type) [Group X] (hX : CFSG.Assembly.InCatalog X) :
    ∃ d, DL X d := by
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.inCatalog_converse X hX
  haveI := hfin
  haveI := hsimp
  by_cases hnc : ∃ a b : X, a * b ≠ b * a
  · exact DL.of_solvable (CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds X hnc hX)
  · push Not at hnc
    letI : CommGroup X := { ‹Group X› with mul_comm := hnc }
    haveI : IsCyclic X := IsSimpleGroup.isCyclic
    refine ⟨1, ?_⟩
    have hs := QuotientGroup.mk'_surjective
      (CFSG.ComponentClassification.OuterAutomorphisms.inner X)
    have hMA : ∀ a b : MulAut X, a * b = b * a := fun a b =>
      (IsCyclic.mulAutMulEquiv X).injective (by rw [map_mul, map_mul, mul_comm])
    have hA : derivedSeries (MulAut X) 1 = ⊥ := derivedSeries_one_eq_bot_of_comm hMA
    unfold DL
    rw [← map_derivedSeries_eq hs, hA, Subgroup.map_bot]

theorem dl_finite_part_proof : ∃ ℓ : ℕ,
    DL (alternatingGroup (Fin 6)) ℓ ∧
      (∀ hv : TauCeti.LieTypeIndex.tits.Valid,
        DL (TauCeti.ValidLieTypeIndex.Group ⟨.tits, hv⟩) ℓ) ∧
      ∀ s : TauCeti.SporadicName, DL s.Group ℓ := by
  have hv0 : TauCeti.LieTypeIndex.tits.Valid := by simp
  obtain ⟨a, ha⟩ := exists_dl_of_inCatalog (alternatingGroup (Fin 6))
    ⟨.alternating 6 (by norm_num), ⟨MulEquiv.refl _⟩⟩
  obtain ⟨t, ht⟩ := exists_dl_of_inCatalog (TauCeti.ValidLieTypeIndex.Group ⟨.tits, hv0⟩)
    ⟨.lie ⟨.tits, hv0⟩, ⟨MulEquiv.refl _⟩⟩
  have hs : ∀ s : TauCeti.SporadicName, ∃ d, DL s.Group d := fun s =>
    exists_dl_of_inCatalog s.Group ⟨.sporadic s, ⟨MulEquiv.refl _⟩⟩
  choose d hd using hs
  refine ⟨max a (max t (Finset.univ.sup d)), ha.mono (le_max_left _ _), fun hv => ?_, fun s => ?_⟩
  · exact ht.mono ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hd s).mono ((Finset.le_sup (Finset.mem_univ s)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

end NikolovSegal.OutDerived
