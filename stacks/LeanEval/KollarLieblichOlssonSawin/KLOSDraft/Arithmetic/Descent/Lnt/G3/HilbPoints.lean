module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.EtaleChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.FibreChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFamilyTwistedEuler
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceRange
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.QuasiAffineClosedInFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation
public import StacksFrontier.AlgebraicGeometry.Quot.C1746Private.HilbertPolynomialHilbertQuot
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeModuleRelativeAmpleTransfer

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# K-points of `Hilb^{P,L}` (S3b): definitions

For `g : Ũ ⟶ U_K` a morphism of schemes of the big fppf site (`U_K = Spec K`), a closed subscheme
`i : Z ⟶ Ũ` gives a family over the test scheme `U_K` (the identity point of `Y = schemeSpace U_K`).
It lies in `hilbertPolynomialHilbert` iff `P n = χ(𝒪_Z ⊗ H^n)` for all `n`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

open AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

section General

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsFinitePresentation B S hS f.hom)
  (L : Space.Modules.{u, u} B S hS X.1 X.2)
  [hL : Stacks.SheafOfModules.IsInvertible (structurePresheaf B S hS X.1)
    ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).property L]
  (P : ℤ → ℤ)

/-- Membership in `Hilb^{P,L}` in terms of twisted Euler characteristics of `(T, 𝒪_Z)`. -/
theorem mem_hilbertPolynomialHilbert_iff_twistedEuler {T : BigFppfOver B S hS}
    (x : HilbertFamilyOver f T) :
    x ∈ (hilbertPolynomialHilbert f hf L P).obj (Opposite.op T) ↔
      ∀ (t : (hilbertCohObject f hf x).testScheme) (n : ℤ),
        P n = @Space.CoherentObject.twistedEuler B S hS (structureSheafQuotSituation f hf).toCoherentSituation
          L hL (hilbertCohObject f hf x) t n :=
  Iff.rfl

end General

section Points

variable {Ut UK : BigFppfOver B S hS} (g : Ut ⟶ UK)

/-- The identity point of `schemeSpace UK` as a test scheme. -/
abbrev idTest : SchemesOverPresheaf B S hS (schemeSpace UK) :=
  CostructuredArrow.mk (𝟙 (schemeSpace UK).obj)

instance isIso_fst_idTest :
    IsIso (pullback.fst (schemeSpaceMap g).hom (idTest (UK := UK)).hom) :=
  inferInstanceAs (IsIso (pullback.fst (schemeSpaceMap g).hom (𝟙 (schemeSpace UK).obj)))

/-- The identification `h_Ũ ≅ X_T` for `T` the identity point. -/
def baseChangeIso : (schemeSpace Ut).obj ≅ schemeBaseChange (schemeSpaceMap g) (idTest (UK := UK)) :=
  (asIso (pullback.fst (schemeSpaceMap g).hom (idTest (UK := UK)).hom)).symm

theorem baseChangeIso_hom_snd :
    (baseChangeIso g).hom ≫ pullback.snd (schemeSpaceMap g).hom (idTest (UK := UK)).hom ≫
      (idTest (UK := UK)).hom = (schemeSpaceMap g).hom := by
  have h := pullback.condition (f := (schemeSpaceMap g).hom) (g := (idTest (UK := UK)).hom)
  rw [baseChangeIso, Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
  exact h.symm

/-- The morphism `h_Z ⟶ X_T = h_Ũ` of presheaves attached to `i : Z ⟶ Ũ`. -/
abbrev closedSubschemeMap {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut) :
    (schemeSpace Uz).obj ⟶ schemeBaseChange (schemeSpaceMap g) (idTest (UK := UK)) :=
  (schemeSpaceMap i).hom ≫ (baseChangeIso g).hom

theorem closedSubschemeMap_snd {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut) :
    closedSubschemeMap g i ≫ pullback.snd _ _ ≫ (idTest (UK := UK)).hom =
      (schemeSpaceMap (i ≫ g)).hom := by
  rw [closedSubschemeMap, Category.assoc, baseChangeIso_hom_snd]
  rfl

/-- The closed subspace `yoneda Z ⊆ X_T = yoneda Ut` (for `T` the identity point). -/
abbrev closedSubschemeSubfunctor {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut) :
    Subfunctor (schemeBaseChange (schemeSpaceMap g) (idTest (UK := UK))) :=
  Subfunctor.range (closedSubschemeMap g i)

/-- A family over the identity point whose closed subspace is the closed subscheme `Z`. -/
structure IsFamilyOfClosedSubscheme {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    (z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK))) : Prop where
  Z_eq : z.Z = closedSubschemeSubfunctor g i

/-- Every closed subscheme of `Ũ`, flat, proper and of finite presentation over `UK`, gives a
Hilbert family over the identity point. -/
theorem exists_hilbertFamily_of_closedImmersion {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    (hi : IsClosedImmersion ((𝒯).map i))
    (hfl : Flat ((𝒯).map (i ≫ g))) (hpr : IsProper ((𝒯).map (i ≫ g)))
    (hfp : FinitePresentation ((𝒯).map (i ≫ g))) :
    ∃ z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK)), IsFamilyOfClosedSubscheme g i z := by
  have hcl : IsClosedImmersion B S hS (schemeSpaceMap i).hom :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.IsClosedImmersion.{u}) i).2 hi
  haveI hmono : Mono (closedSubschemeMap g i) := by
    have h1 : Mono (schemeSpaceMap i).hom := mono_of_isClosedImmersion B S hS _ hcl
    have h2 : Mono (baseChangeIso g).hom := inferInstance
    exact @mono_comp _ _ _ _ _ _ h1 _ h2
  have hclS : IsClosedSubspace B S hS (closedSubschemeSubfunctor g i) := by
    rw [closedSubschemeSubfunctor, closedSubschemeMap, Subfunctor.range_comp]
    exact isClosedSubspace_mapIso B S hS (baseChangeIso g) _
      (isClosedSubspace_range_yoneda_map B S hS i hi)
  have hι : (closedSubschemeSubfunctor g i).ι ≫ pullback.snd _ _ ≫ (idTest (UK := UK)).hom =
      inv (Subfunctor.toRange (closedSubschemeMap g i)) ≫ (schemeSpaceMap (i ≫ g)).hom := by
    rw [← closedSubschemeMap_snd g i, ← Category.assoc, ← Category.assoc,
      ← inv_toRange_comp (closedSubschemeMap g i), Category.assoc, Category.assoc]
    rfl
  have hι' : (closedSubschemeSubfunctor g i).ι ≫
      pullback.snd (schemeSpaceMap g).hom (idTest (UK := UK)).hom =
      inv (Subfunctor.toRange (closedSubschemeMap g i)) ≫ (schemeSpaceMap (i ≫ g)).hom :=
    hι
  let V : AlgebraicSpaces B S hS := ⟨(closedSubschemeSubfunctor g i).toFunctor, hclS.1⟩
  have e : IsIso (inv (Subfunctor.toRange (closedSubschemeMap g i))) := inferInstance
  refine ⟨⟨closedSubschemeSubfunctor g i, hclS, ?_, ?_, ?_⟩, ⟨rfl⟩⟩
  · rw [hι']
    have := isFinitePresentation_isStableUnderBaseChange B S hS
    exact morphismProperty_homMk_comp_of_isIso (V := V) (W := schemeSpace Uz)
      (Z := schemeSpace UK)
      (fun ⦃V W : AlgebraicSpaces B S hS⦄ (k : V ⟶ W) => IsFinitePresentation B S hS k.hom)
      MorphismProperty.IsStableUnderBaseChange.respectsIso _ _
      (isFinitePresentation_yoneda_map B S hS (i ≫ g) hfp)
  · rw [hι']
    have := isFlat_isStableUnderBaseChange B S hS
    exact morphismProperty_homMk_comp_of_isIso (V := V) (W := schemeSpace Uz)
      (Z := schemeSpace UK)
      (fun ⦃V W : AlgebraicSpaces B S hS⦄ (k : V ⟶ W) => IsFlat B S hS k.hom)
      MorphismProperty.IsStableUnderBaseChange.respectsIso _ _
      (isFlat_yoneda_map B S hS (i ≫ g) hfl)
  · rw [hι']
    have := isProper_isStableUnderBaseChange B S hS
    exact morphismProperty_homMk_comp_of_isIso (V := V) (W := schemeSpace Uz)
      (Z := schemeSpace UK)
      (fun ⦃V W : AlgebraicSpaces B S hS⦄ (k : V ⟶ W) => IsProper B S hS k.hom)
      MorphismProperty.IsStableUnderBaseChange.respectsIso _ _
      (isProper_yoneda_map B S hS (i ≫ g) hpr)

/-- The module `Φ H` on `schemeSpace Ut` attached to a module `H` on the scheme of `Ut`. -/
abbrev spaceModuleOf (H : ((𝒯).obj Ut).Modules) :
    Space.Modules.{u, u} B S hS (schemeSpace Ut).1 (schemeSpace Ut).2 :=
  (Space.representedSmallEtaleModuleEquivalence B S hS Ut).functor.obj
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((𝒯).obj Ut) Ut.left.property).obj H)

section Fibre

variable {Uz : BigFppfOver B S hS}

theorem chi_baseChange {K κ : Type u} [Field K] [Field κ] [Algebra K κ] {Z Zt : Scheme.{u}}
    (gt : Zt ⟶ Z) (ft : Zt ⟶ Spec (.of κ)) (gZ : Z ⟶ Spec (.of K)) [IsProper gZ]
    (hsq : IsPullback gt ft gZ (Spec.map (CommRingCat.ofHom (algebraMap K κ)))) (F : Z.Modules)
    [F.IsQuasicoherent]
    (hvan : ∀ j : ℕ, 3 ≤ j → Module.finrank K (cohomologyOverField K gZ F j) = 0) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (Module.finrank κ
      (cohomologyOverField κ ft ((Scheme.Modules.pullback gt).obj F) j) : ℤ) =
      KLOS.HI.chi gZ F := by
  have hbc : ∀ j : ℕ, Module.finrank κ
      (cohomologyOverField κ ft ((Scheme.Modules.pullback gt).obj F) j) =
      Module.finrank K (cohomologyOverField K gZ F j) := fun j =>
    finrank_cohomologyOverField_baseChange_field K κ gt ft gZ hsq F j
  simp_rw [hbc]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · rfl
  · intro j hj
    by_contra hjn
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hjn
    apply hj
    simp [hvan j hjn]


theorem exists_ringHom_of_spec_hom {K κ : Type u} [Field K] [Field κ]
    (ψ : Spec (.of κ) ⟶ Spec (.of K)) :
    ∃ φ : K →+* κ, ψ = Spec.map (CommRingCat.ofHom φ) :=
  ⟨(Spec.preimage ψ).hom, by simp⟩

theorem isPullback_comp_iso {C : Type*} [Category C] {Zt Z A A' B : C} {gt : Zt ⟶ Z}
    {ft : Zt ⟶ A} {gZ : Z ⟶ B} {ψ : A ⟶ B} (e : B ⟶ A') [IsIso e]
    (hsq : IsPullback gt ft gZ ψ) : IsPullback gt ft (gZ ≫ e) (ψ ≫ e) :=
  hsq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso e) (by simp) (by simp) (by simp)
    (by simp)


/-- The hypothesis-free inclusion `Φ H` is invertible. -/
theorem isInvertible_spaceModuleOf (H : ((𝒯).obj Ut).Modules)
    [hH : SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H] :
    Stacks.SheafOfModules.IsInvertible (structurePresheaf B S hS (schemeSpace Ut).obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (schemeSpace Ut).1 (schemeSpace Ut).2).O).property (spaceModuleOf H) :=
  Space.isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule
    B S hS Ut H (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ H hH)

/-- The sheaf `i^* (H^n)` on the closed subscheme `Z`. -/
abbrev closedTwist (H : ((𝒯).obj Ut).Modules)
    [SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H]
    (i : Uz ⟶ Ut) (n : ℤ) : ((𝒯).obj Uz).Modules :=
  (Scheme.Modules.pullback ((𝒯).map i)).obj (KLOS.HI.tw H n)


end Fibre

end Points

end KLOS.Descent.Lnt.G3

end
