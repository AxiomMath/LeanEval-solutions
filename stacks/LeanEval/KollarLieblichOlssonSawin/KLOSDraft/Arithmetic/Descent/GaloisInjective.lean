module

public import StacksFrontier.AlgebraicGeometry.Cube.SectionNeighbourhood
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.TrivialNearFibre
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Nonvanishing
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FlatTrace
public import StacksFrontier.AlgebraicGeometry.Descent.FaithfullyFlatPushforwardUnit
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SplitQuotientComplementNonvanishing
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechComparison

set_option maxSynthPendingDepth 3

/-!
# `Pic(X) → Pic(X_L)` is injective when `Γ(X_L, 𝒪)` is a field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Descent

/-- A nowhere vanishing global section trivializes an invertible module. -/
theorem nonempty_iso_unit_of_nonvanishingLocus_eq_univ {Y : Scheme.{u}} (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) (t : Γ(L, ⊤))
    (ht : Stacks.Ample.nonvanishingLocus L t = Set.univ) :
    Nonempty (L ≅ SheafOfModules.unit _) := by
  have hN' : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ L
    ((Stacks.NonvanishingSpelling.sectionsEquiv Y L).symm t)
    ((Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq Y L t).trans ht)
  exact ⟨(asIso (L.unitHomEquiv.symm
    ((Stacks.NonvanishingSpelling.sectionsEquiv Y L).symm t))).symm⟩

/-- **`Pic(X) → Pic(X_L)` is injective when `Γ(X_L, 𝒪)` is a field.** For `X` separated and
quasi-compact over `K`, `Y = X ×_K Spec L` (any field extension `L/K`) and `Γ(Y, 𝒪)` a field (e.g.
`= L`): an invertible `M` on `X` with `M_L` trivial is trivial. Proof: flat base change makes
`Γ(X,M) → Γ(Y, M_L)` hit a nonzero section `t`; some `s ∈ Γ(X,M)` pulls back to a nonzero (hence
nowhere vanishing, as `Γ(Y,𝒪)` is a field) section, so `s` vanishes nowhere and trivializes `M`. -/
theorem pic_eq_zero_of_pullback_eq_zero {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of L))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsSeparated p] [CompactSpace X] (hY : IsField Γ(Y, ⊤)) (x : X.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom g x = 0) : x = 0 := by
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
  set q := Spec.map (CommRingCat.ofHom (algebraMap K L)) with hqdef
  obtain ⟨hqflat, hqsurj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hgflat : Flat g := MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip hqflat
  have hgsurj : Surjective g := MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip hqsurj
  have e : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit _ := by
    have h1 := Stacks.SheafOfModules.pullbackPicardHom_picardClass g M hM
    have h2 := h1.symm.trans hx
    have h3 := (Stacks.SheafOfModules.picardClass_eq_zero_iff Y.presheaf Y.ringCatIsSheaf _ _).1 h2
    exact h3.some
  have hflat : RingHom.Flat (q.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).hom :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.flat_appLE_Spec_map (CommRingCat.ofHom (algebraMap K L))
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have hbij := Stacks.FlatTrace.bijective_sectionsBaseChangeMap_of_isSeparated H M hflat ⊤
    isCompact_univ
  have hex : ∃ s : Γ(M, ⊤), Stacks.NonvanishingPullback.pullbackGlobalSection g M s ≠ 0 := by
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule p M ⊤
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule (g ≫ p)
      ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule k
      ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseTower H
      ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
    by_contra hcon
    push Not at hcon
    have h1 : (1 : Γ(Y, ⊤)) ≠ 0 := by haveI : Nontrivial Γ(Y, ⊤) := ⟨hY.exists_pair_ne⟩; exact one_ne_zero
    set t0 : Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
      e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)) with ht0
    have ht0ne : t0 ≠ 0 := by
      intro h0
      have hcomp : ∀ z : Γ(Y, ⊤), e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) z) = z :=
        fun z => congrArg (fun φ => (φ.val.app (op ⊤)).hom z) e.inv_hom_id
      apply h1
      rw [← hcomp 1, ← ht0, h0]; exact map_zero _
    obtain ⟨z, hz⟩ := hbij.2 t0
    have hall : ∀ z, Stacks.AlgebraicGeometry.SectionsBaseChange.sectionsBaseChangeMap H M ⊤ z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero _
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
      | tmul b m =>
        rw [Stacks.AlgebraicGeometry.SectionsBaseChange.sectionsBaseChangeMap_tmul H M ⊤ b m]
        have := hcon m
        rw [show Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections g M ⊤ m = 0 from this,
          smul_zero]
    exact ht0ne (hz ▸ hall z)
  obtain ⟨s, hs⟩ := hex
  have huniv : Stacks.Ample.nonvanishingLocus M s = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := hgsurj.1 x
    refine (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff g M s y).1 ?_
    exact Stacks.ProjectiveBundle.mem_nonvanishingLocus_of_iso_unit _ e hY _ hs y
  obtain ⟨e0⟩ := nonempty_iso_unit_of_nonvanishingLocus_eq_univ M hM s huniv
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff X.presheaf X.ringCatIsSheaf M0 hM0).2
    ⟨e0⟩

end KLOS.Descent

end
