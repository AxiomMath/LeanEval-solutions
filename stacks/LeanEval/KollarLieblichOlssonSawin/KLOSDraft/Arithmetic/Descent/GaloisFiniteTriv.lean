module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisFiniteStage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisKernel

set_option maxSynthPendingDepth 3

/-!
# A trivial pullback to an algebraic extension is trivial over a finite subextension
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.SectionsBaseChange

universe u

namespace KLOS.Descent

/-- If the pullback of a quasi-coherent invertible `M` to `Y` is trivial, then it has a trivializing
section `t` which is a finite sum `∑ k^♯(bᵢ) • g^* mᵢ`, hence there is such a sum with empty
vanishing locus. -/
theorem exists_list_nonvanishing_of_pullback_iso_unit {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [IsSeparated p] [CompactSpace X] [Algebra.IsAlgebraic K K'] (M : X.Modules) [M.IsQuasicoherent]
    (e : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit _) :
    ∃ l : List (Γ(Spec (CommRingCat.of K'), ⊤) × Γ(M, ⊤)),
      Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
        (l.map fun bm => k.appTop bm.1 • pullbackGlobalSections g M bm.2).sum = Set.univ := by
  set q := Spec.map (CommRingCat.ofHom (algebraMap K K')) with hqdef
  obtain ⟨hqflat, hqsurj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K K'))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hflat : RingHom.Flat (q.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).hom :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.flat_appLE_Spec_map (CommRingCat.ofHom (algebraMap K K'))
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have hbij := Stacks.FlatTrace.bijective_sectionsBaseChangeMap_of_isSeparated H M hflat ⊤
    isCompact_univ
  -- the nonvanishing section `t`
  set t : Γ((Scheme.Modules.pullback g).obj M, ⊤) := e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)) with ht
  have hnv : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M) t = Set.univ := by
    have e1 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso e.symm (1 : Γ(Y, ⊤))
    refine Eq.trans e1 ?_
    exact Set.eq_univ_of_forall fun p =>
      Stacks.Ample.Γgerm_notMem_maximalSmul_of_eq_one Y p (1 : Γ(Y, ⊤)) rfl
  obtain ⟨l, hl⟩ := exists_list_rep_of_bijective p g k H M hbij t
  exact ⟨l, by rw [← hl]; exact hnv⟩

/-- A trivializing sum already trivializes the pullback to a finite subextension. -/
theorem exists_finite_pullback_iso_unit {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K')))) (M : X.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
    (l : List (Γ(Spec (CommRingCat.of K'), ⊤) × Γ(M, ⊤)))
    (hnv : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
        (l.map fun bm => k.appTop bm.1 • pullbackGlobalSections g M bm.2).sum = Set.univ) :
    ∃ L : IntermediateField K K', FiniteDimensional K L ∧
      Nonempty ((Scheme.Modules.pullback
        (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L))))).obj M ≅
          SheafOfModules.unit _) := by
  obtain ⟨L, hfin, r, hr⟩ := exists_finite_subfield (K := K) (l.map Prod.fst)
  obtain ⟨h, hg, hk, hsurj, -⟩ := exists_tower_map L p g k H
  have ht' : (l.map fun bm => k.appTop bm.1 • pullbackGlobalSections g M bm.2).sum =
      ((l.map fun bm => (r bm.1, bm.2)).map fun bm =>
      k.appTop ((Spec.map (CommRingCat.ofHom (algebraMap L K'))).appTop bm.1) •
        pullbackGlobalSections g M bm.2).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun bm hbm => ?_
    simp only [Function.comp]
    rw [hr bm.1 (List.mem_map_of_mem hbm)]
  have hσ := nonvanishing_descends g k M
    (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (Spec.map (CommRingCat.ofHom (algebraMap L K'))) h hg hk hsurj
    (l.map fun bm => (r bm.1, bm.2)) _ ht' hnv
  have hinvN := Stacks.RingedSpace.modulePullback_isInvertible
    (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toLRSHom.toShHom M
  obtain ⟨e0⟩ := nonempty_iso_unit_of_nonvanishingLocus_eq_univ _ hinvN _ hσ
  exact ⟨L, hfin, ⟨e0⟩⟩

theorem exists_finite_pullback_eq_zero {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K']
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [IsSeparated p] [CompactSpace X] (x : X.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom g x = 0) :
    ∃ L : IntermediateField K K', FiniteDimensional K L ∧
      Stacks.SheafOfModules.pullbackPicardHom
        (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))) x = 0 := by
  obtain ⟨M0, hM0, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf
    X.ringCatIsSheaf x
  let M : X.Modules := M0
  have hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M := hM0
  have hq : M.IsQuasicoherent := by
    have hN' : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
        X.ringCatSheaf.property M :=
      Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hM
    have : Stacks.Ample.IsInvertibleModule X M := hN'
    exact Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M
  haveI := hq
  have e : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit _ := by
    have h1 := Stacks.SheafOfModules.pullbackPicardHom_picardClass g M hM
    have h2 := h1.symm.trans hx
    have h3 := (Stacks.SheafOfModules.picardClass_eq_zero_iff Y.presheaf Y.ringCatIsSheaf _ _).1 h2
    exact h3.some
  obtain ⟨l, hnv⟩ := exists_list_nonvanishing_of_pullback_iso_unit p g k H M e
  obtain ⟨L, hfin, ⟨e0⟩⟩ := exists_finite_pullback_iso_unit p g k H M hM l hnv
  refine ⟨L, hfin, ?_⟩
  have h1 := Stacks.SheafOfModules.pullbackPicardHom_picardClass
    (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))) M hM
  exact h1.trans ((Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨e0⟩)

/-- **Kernel of `Pic(X) → Pic(X_{K'})` is torsion** for `K'/K` algebraic and `X` separated and
quasi-compact over `K`: a class dying over `K'` already dies over a finite subextension `L`, hence
is killed by `[L : K]`. -/
theorem isOfFinAddOrder_of_pullback_algebraic {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K']
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [IsSeparated p] [CompactSpace X] (x : X.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom g x = 0) : IsOfFinAddOrder x := by
  obtain ⟨L, hL, hxL⟩ := exists_finite_pullback_eq_zero p g k H x hx
  exact isOfFinAddOrder_of_pullback_eq_zero (L := L) p x hxL

end KLOS.Descent

end
