module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2Coherent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1AffineAux
public import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Vanishing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs

set_option maxSynthPendingDepth 3

/-!
# L2, node (2): the support of `Rⁿ p₂_* Q` is zero-dimensional (decomposition)

Route: for `Z` a finite set of rational points and fibre cohomology vanishing off `Z`:
* `cohVanishOn_preimage_of_fibres_snd` (S-B for `p₂`): `Hⁿ(p₂⁻¹ V, Q) = 0` for every affine open
  `V ⊆ Y ∖ Z'` (`Z'` the closed points `Z`); this is the mirror of `cohVanishOn_preimage_of_fibres`
  (`PicZeroL1Affine`, the `p₁` version) and follows from it by the symmetry of `X ⊗ Y`;
* `not_mem_supp_of_cohVanishOn`: `Rⁿ p₂_* Q` has zero stalk at `x` as soon as `Hⁿ(p₂⁻¹ W, Q) = 0`
  on all affine `W` in a neighbourhood of `x`;
* hence `supp Rⁿ ⊆ Z'`, a finite set of closed points, a discrete subspace: dimension `≤ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

attribute [local instance 10000] HasDerivedCategory.standard

instance : Unique (𝟙_ (Ob L)).left := inferInstanceAs (Unique (Spec (.of L)))

theorem isPullback_sliceX (X Y : Ob L) (y : 𝟙_ (Ob L) ⟶ Y) :
    IsPullback (sliceX Y (X := X) y).left X.hom (snd X Y).left y.left := by
  have h1 : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom := isPullback_fst_snd X Y
  have hy : y.left ≫ Y.hom = 𝟙 _ := by
    simpa using Over.w y
  have h2 : IsPullback (𝟙 X.left) X.hom X.hom (𝟙 (Spec (.of L))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have e1 : (sliceX Y (X := X) y).left ≫ (fst X Y).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp [sliceX]
  refine IsPullback.of_right ?_ ?_ h1
  · rw [e1, hy]; exact h2
  · rw [← Over.comp_left]
    simp [sliceX]

theorem exists_fibre_iso_snd {X Y : Ob L} {T Zp : Scheme.{u}} (ξ : T ⟶ Y.left)
    (σ : Spec (.of L) ⟶ T) [IsIso σ] (hσ : σ ≫ ξ ≫ Y.hom = 𝟙 _) (fpp : Zp ⟶ T)
    (gpp : Zp ⟶ (X ⊗ Y).left) (h : IsPullback gpp fpp (snd X Y).left ξ) (y : 𝟙_ (Ob L) ⟶ Y)
    (hy : y.left = σ ≫ ξ) :
    ∃ e : X.left ≅ Zp, e.hom ≫ gpp = (sliceX Y (X := X) y).left := by
  have hA : IsPullback gpp (fpp ≫ inv σ) (snd X Y).left (σ ≫ ξ) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (asIso σ).symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have hB := isPullback_sliceX X Y y
  rw [hy] at hB
  exact ⟨IsPullback.isoIsPullback _ _ hB hA, IsPullback.isoIsPullback_hom_fst _ _ hB hA⟩

/-- **S-B for `p₂`.** Mirror of `cohVanishOn_preimage_of_fibres'` (copy of its proof with the two
factors exchanged). -/
theorem cohVanishOn_preimage_of_fibres_snd [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (V : Y.left.Opens) (hV : IsAffineOpen V)
    (h : ∀ (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ), Set.range y.left ⊆ V →
      Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n)) :
    CohVanishOn Q.M ((snd X Y).left ⁻¹ᵁ V) := by
  haveI := isLocallyNoetherian_left_aux Y
  haveI := isLocallyNoetherian_left_aux (X ⊗ Y)
  haveI : IsProper (snd X Y).left := isProper_snd_left
  set p := (snd X Y).left with hp
  set U := p ⁻¹ᵁ V with hU
  refine cohVanishOn_of_restrict Q.M U fun n => ?_
  refine (((moduleGlobalSections U.toScheme).rightDerived n).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app Q.M)).isZero_iff.2 ?_
  let F : U.toScheme.Modules := (Scheme.Modules.pullback U.ι).obj Q.M
  let f : U.toScheme ⟶ Spec (.of Γ(Y.left, V)) := (p ∣_ V) ≫ hV.isoSpec.hom
  haveI : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : IsProper f := by
    haveI : IsProper (p ∣_ V) := inferInstance
    exact inferInstanceAs (IsProper ((p ∣_ V) ≫ hV.isoSpec.hom))
  haveI : Stacks.SheafOfModules.IsInvertible (X ⊗ Y).left.sheaf.obj
      (X ⊗ Y).left.ringCatSheaf.property Q.M := Q.inv
  let M : (X ⊗ Y).left.Modules := Q.M
  haveI : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible (X ⊗ Y).left M
  haveI : F.IsCoherent := isCoherent_pullback U.ι M
  haveI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  haveI : Flat p := by
    haveI : Flat X.hom := inferInstance
    exact MorphismProperty.of_isPullback (isPullback_fst_snd X Y) this
  haveI : Flat f := by
    haveI : Flat (p ∣_ V) := inferInstance
    exact inferInstanceAs (Flat ((p ∣_ V) ≫ hV.isoSpec.hom))
  haveI : Stacks.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2 F :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
      (Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback U.ι Q.M
        (h := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ Q.inv))
  have hflat : IsFlatOver f.toLRSHom.toShHom F :=
    DescentLocusComparison.isFlatOver_of_isInvertible f F
  refine isZero_rightDerived_of_closed_fibres f F hflat ?_ n
  intro m hm Zp fp gp hpb i
  let A := Γ(Y.left, V)
  let ξ : Spec (.of m.ResidueField) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫ hV.isoSpec.inv ≫ V.ι
  have hpb1 : IsPullback gp fp (p ∣_ V)
      (Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫ hV.isoSpec.inv) :=
    hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) hV.isoSpec.symm (by simp) (by simp)
      (by simp [f]) (by simp)
  have hpb2 : IsPullback (gp ≫ U.ι) fp p ξ := by
    have := hpb1.paste_horiz (isPullback_morphismRestrict p V).flip
    simpa [ξ] using this
  haveI : LocallyOfFiniteType (hV.isoSpec.inv ≫ V.ι ≫ Y.hom) := inferInstance
  obtain ⟨σ, hσiso, hσ⟩ := exists_iso_residueField_of_maximal (L := L) (A := A)
    (hV.isoSpec.inv ≫ V.ι ≫ Y.hom) m
  have hσ' : σ ≫ ξ ≫ Y.hom = 𝟙 _ := by simpa [ξ] using hσ
  let y : 𝟙_ (Ob L) ⟶ Y := Over.homMk (σ ≫ ξ) (by simpa using hσ')
  have hyl : y.left = σ ≫ ξ := rfl
  have hrange : Set.range y.left ⊆ V := by
    have hy2 : y.left = (σ ≫ Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫
        hV.isoSpec.inv) ≫ V.ι := by simp [hyl, ξ]
    rw [hy2]
    rintro _ ⟨t, rfl⟩
    rw [← Scheme.Opens.range_ι V]
    exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_fibre_iso_snd (X := X) (Y := Y) ξ σ hσ' fp (gp ≫ U.ι) hpb2 y hyl
  have hx : Subsingleton (((moduleGlobalSections X.left).rightDerived i).obj
      ((Scheme.Modules.pullback (sliceX Y (X := X) y).left).obj M)) := h y i hrange
  let G : Zp.Modules := (Scheme.Modules.pullback gp).obj F
  refine subsingleton_rightDerived_of_iso e G i ?_
  refine subsingleton_rightDerived_of_modIso ?_ i hx
  exact ((Scheme.Modules.pullbackComp e.hom gp).app F) ≪≫
    ((Scheme.Modules.pullbackComp (e.hom ≫ gp) U.ι).app M) ≪≫
    ((Scheme.Modules.pullbackCongr (by rw [Category.assoc, he])).app M)

/-- The image of a rational point `y : 𝟙_ ⟶ Y` is a closed subset of `Y`. -/
theorem isClosed_range_rationalPoint {Y : Ob L} [IsProper Y.hom] (y : 𝟙_ (Ob L) ⟶ Y) :
    IsClosed (Set.range y.left) := by
  have hw : y.left ≫ Y.hom = 𝟙 _ := Over.w y
  haveI : IsClosedImmersion (y.left ≫ Y.hom) := by rw [hw]; infer_instance
  haveI : IsClosedImmersion y.left := IsClosedImmersion.of_comp y.left Y.hom
  exact y.left.isClosedEmbedding.isClosed_range

theorem isZero_stalk_of_isZero_nhds {T : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} T)
    (x : T) (U : Opens T) (hx : x ∈ U) {B : Set (Opens T)} (hB : Opens.IsBasis B)
    (hP : ∀ W ∈ B, W ≤ U → IsZero (P.obj (op W))) : IsZero (P.stalk x) := by
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩
  have hz (c : P.stalk x) : c = 0 := by
    obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.germ_exist P (x := x) c
    obtain ⟨W, hW, hxW, hWVU⟩ := (Opens.isBasis_iff_nbhd.1 hB) (show x ∈ V ⊓ U from ⟨hxV, hx⟩)
    have hWV : W ≤ V := hWVU.trans inf_le_left
    have hWU : W ≤ U := hWVU.trans inf_le_right
    rw [← hs, ← TopCat.Presheaf.germ_res_apply P (homOfLE hWV) x hxW s,
      (AddCommGrpCat.isZero_iff_subsingleton.mp (hP W hW hWU)).elim (P.map (homOfLE hWV).op s) 0]
    simp
  rw [hz a, hz b]


section
open Stacks.Cohomology.HigherDirectImagePresheaf RingedSpaceModuleAdjunction
open Stacks.AffineHigherDirectImage

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance] RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint

theorem not_mem_supp_rightDerivedPlus_pushforward {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (n : ℕ) (U : S.Opens) (x : S) (hx : x ∈ U)
    (hvan : ∀ W : S.Opens, IsAffineOpen W → W ≤ U →
      IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ W) n F)) :
    x ∉ _root_.SheafOfModules.supp (((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj F) := by
  have e := (higherDirectImage_iso_sheafify_preimageCohomology
      (Stacks.SchemeCohomology.hom f) n).app F
  rw [_root_.SheafOfModules.supp_eq_of_iso (X := S) (M := ((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj F) e]
  intro hmem
  have hN := (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).1 hmem
  have hP0 : IsZero ((preimageCohomologyPresheaf f F n).stalk x) :=
    isZero_stalk_of_isZero_nhds _ x U hx S.isBasis_affineOpens fun W hW hWU =>
      (hvan W hW hWU).of_iso
        ((preimageCohomologyPresheaf_evaluation_iso (Stacks.SchemeCohomology.hom f) W n).app F)
  set J := Opens.grothendieckTopology (S : Type u)
  have hSt : IsZero (TopCat.Presheaf.stalk
      ((presheafToSheaf J AddCommGrpCat.{u}).obj (preimageCohomologyPresheaf f F n)).1 x) := by
    refine hP0.of_iso ?_
    have hUnit : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app
          (preimageCohomologyPresheaf f F n))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
    exact (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app
        (preimageCohomologyPresheaf f F n)))).symm
  have e2 := (sheafToPresheaf J AddCommGrpCat.{u}).mapIso
    ((PresheafOfModules.sheafificationCompToSheaf
      (𝟙 (structureSheafRing (Stacks.SchemeCohomology.ringedSpace S)).obj)).app
      (((cohFunctor (opensMap (Stacks.SchemeCohomology.hom f))
        (structureSheafRing (Stacks.SchemeCohomology.ringedSpace X))
        (structureSheafRing (Stacks.SchemeCohomology.ringedSpace S))
        (structureSheafHom (Stacks.SchemeCohomology.hom f))).rightDerived n).obj F))
  have hz := hSt.of_iso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e2)
  exact (not_nontrivial_iff_subsingleton.2 (AddCommGrpCat.isZero_iff_subsingleton.1 hz)) hN

end


/-- A point `x` is not in the support of `Rⁿ f_* F` when `Hⁿ(f⁻¹ W, F) = 0` for all affine `W`
in a neighbourhood `U` of `x`. -/
theorem not_mem_supp_higherDirectImage_of_cohVanishOn {X Y : Ob L} (Q : LineBundle (X ⊗ Y))
    (n : ℕ) (U : Y.left.Opens) (x : Y.left) (hx : x ∈ U)
    (h : ∀ W : Y.left.Opens, IsAffineOpen W → W ≤ U →
      CohVanishOn Q.M ((snd X Y).left ⁻¹ᵁ W)) :
    x ∉ SheafOfModules.supp
      (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus n).obj Q.M) :=
  not_mem_supp_rightDerivedPlus_pushforward (snd X Y).left Q.M n U x hx fun W hW hWU =>
    (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup.{u}
      (X ⊗ Y).left.ringCatSheaf ((snd X Y).left ⁻¹ᵁ W) n Q.M).1
      (h W hW hWU n)

/-- A subset of a finite set of closed points is a discrete space: dimension `≤ 0`. -/
theorem topologicalKrullDim_le_zero_of_subset_finite {T : Type*} [TopologicalSpace T]
    (S F : Set T) (hS : S ⊆ F) (hF : F.Finite) (hcl : ∀ x ∈ F, IsClosed ({x} : Set T)) :
    topologicalKrullDim S ≤ 0 := by
  haveI : Finite S := (hF.subset hS).to_subtype
  haveI : T1Space S := ⟨fun x => isClosed_induced_iff.2
    ⟨{x.1}, hcl x.1 (hS x.2), by ext; simp [Subtype.ext_iff]⟩⟩
  haveI : DiscreteTopology S := inferInstance
  exact topologicalKrullDim_zero_of_discreteTopology S

/-- **Node (2)**, assembled. -/
theorem higherDirectImage_support_le_zero' [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (Z : Set (𝟙_ (Ob L) ⟶ Y)) (hZ : Z.Finite)
    (hout : ∀ y ∉ Z, ∀ n,
      Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n))
    (n : ℕ) :
    topologicalKrullDim (SheafOfModules.supp
      (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus n).obj Q.M)) ≤ 0 := by
  set Z' : Set Y.left := ⋃ y ∈ Z, Set.range y.left with hZ'
  have hfin : Z'.Finite := hZ.biUnion fun y _ => Set.finite_range _
  have hcl : IsClosed Z' := hZ.isClosed_biUnion fun y _ => isClosed_range_rationalPoint y
  have hsub : SheafOfModules.supp
      (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus n).obj Q.M) ⊆ Z' := by
    intro x hx
    by_contra hxZ
    refine not_mem_supp_higherDirectImage_of_cohVanishOn Q n ⟨Z'ᶜ, hcl.isOpen_compl⟩ x hxZ
      (fun W hW hWU => ?_) hx
    refine cohVanishOn_preimage_of_fibres_snd Q W hW fun y m hy => hout y (fun hyZ => ?_) m
    obtain ⟨z, hz⟩ := (Set.range_nonempty y.left)
    exact hWU (hy hz) (Set.mem_biUnion hyZ hz)
  refine topologicalKrullDim_le_zero_of_subset_finite _ Z' hsub hfin fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
  have := isClosed_range_rationalPoint y
  rwa [show Set.range y.left = {x} from
    (Set.eq_singleton_iff_unique_mem.2 ⟨hxy, fun z ⟨a, ha⟩ => by
      obtain ⟨b, hb⟩ := hxy
      rw [← ha, ← hb, Subsingleton.elim a b]⟩)] at this

end KLOS.AV

end
