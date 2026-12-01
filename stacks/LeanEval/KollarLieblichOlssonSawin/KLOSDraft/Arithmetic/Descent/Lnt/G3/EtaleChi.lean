module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.HilbertPolynomialComparison

set_option maxSynthPendingDepth 3

/-!
# Étale-site Euler characteristic vs Zariski Euler characteristic (S3a, generic part)

Let `(T, 𝓕)` be an object of `Coh_{X/B}` and `t ∈ T`.  If the fibre `X_t` is identified with the
algebraic space of a scheme `U` over `Spec κ(t)` (an isomorphism `e` compatible with the
projections to `Spec κ(t)`) and the module `𝓕_t ⊗ (L^n)_t` becomes the associated module of a
quasi-coherent `𝒪_U`-module `G`, then `twistedEuler L A t n` is the alternating sum of the
`κ(t)`-dimensions of the Zariski cohomology `Hⁱ(U, G)`.

This is the generic form of `ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_hilbertPolynomial`
(Stacks 03DW over `κ(t)`), with the projective-space data replaced by hypotheses.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

open Opposite

variable {D : Space.CoherentSituation B S hS} (A : Space.CoherentObject D) (t : A.testScheme)

/-- The ring map `κ(t) ⟶ Γ(U, 𝒪)` on the algebraic space of a scheme `U` over `Spec κ(t)`,
through the structure morphism `s`. -/
abbrev spaceFieldHom (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t) :
    A.testScheme.residueField t →+* Stacks.Cohomology.SiteModules.GlobalSectionRing
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Space.smallEtaleRingedSite B S hS
        (schemeSpace U).1 (schemeSpace U).2).O)) :=
  (Space.globalSectionsRingHom B S hS (schemeSpace U).1 (schemeSpace U).2
      (schemeSpaceMap s).hom).comp
    (Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv.hom

/-- The associated module of Stacks 03DX on the algebraic space of a scheme `U`. -/
abbrev assocModule (U : BigFppfOver B S hS) :
    ((𝒯).obj U).Modules ⥤ SheafOfModules.{u} (Space.representedStructureRingSheaf B S hS U) :=
  _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((𝒯).obj U) U.left.property ⋙
    (Space.representedSmallEtaleModuleEquivalence B S hS U).functor

/-- The structure morphism `U ⟶ Spec κ(t)` as a morphism of schemes. -/
abbrev structureMorphism (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t) :
    (𝒯).obj U ⟶ Spec (.of (A.testScheme.residueField t)) :=
  (𝒯).map s

/-- The ring map `κ(t) ⟶ Γ(U, 𝒪_U)` of `cohomologyOverField`. -/
abbrev zariskiFieldHom (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t) :
    A.testScheme.residueField t →+* ((𝒯).obj U).ringCatSheaf.obj.obj (Opposite.op ⊤) :=
  ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv ≫
    (structureMorphism A t U s).appLE ⊤ ⊤ (by simp)).hom

/-- The structure morphism, through the identity chart, is the structure morphism. -/
theorem chartToScheme_idChart (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t) :
    Space.chartToScheme B S hS (schemeSpace U).1 (schemeSpaceMap s).hom (Space.idChart B S hS U) =
      s := by
  apply Yoneda.fullyFaithful.map_injective
  simp only [Space.chartToScheme, Functor.FullyFaithful.map_preimage]
  exact Category.id_comp _

/-- The two readings of a scalar of `κ(t)` agree on the open `⊤`. -/
theorem fieldHom_compatible (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t)
    (a : A.testScheme.residueField t) :
    (Space.representedSchemeStructureSheaf B S hS U).obj.map
        (Space.representedTopToIdChartAlong B S hS U).op
        ((Stacks.Cohomology.SiteModules.globalSectionEval
          (Space.representedStructureRingSheaf B S hS U)
          (Opposite.op (Space.idChart B S hS U))) (spaceFieldHom A t U s a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((𝒯).obj U) U.left.property).hom.app (Opposite.op ⊤) (zariskiFieldHom A t U s a) := by
  have key : ∀ x, (Space.representedSchemeStructureSheaf B S hS U).obj.map
      (Space.representedTopToIdChartAlong B S hS U).op x =
        (Scheme.Γ.map ((associatedBigEtaleSite B).inclusion.map
          (Space.representedTopToIdChartAlong B S hS U).hom.left).op).hom x := fun _ => rfl
  refine (key _).trans ?_
  rw [Space.representedTopToIdChartAlong_hom_left]
  have hev : (Stacks.Cohomology.SiteModules.globalSectionEval
          (Space.representedStructureRingSheaf B S hS U)
          (Opposite.op (Space.idChart B S hS U))) (spaceFieldHom A t U s a) =
      (Scheme.Γ.map ((𝒯).map (Space.chartToScheme B S hS (schemeSpace U).1
        (schemeSpaceMap s).hom (Space.idChart B S hS U))).op).hom
        ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv.hom a) := rfl
  rw [hev, chartToScheme_idChart]
  have hcomp : Scheme.Γ.map ((𝒯).map s).op ≫
      Scheme.Γ.map ((⊤ : ((𝒯).obj U).Opens).ι).op =
      (structureMorphism A t U s).appLE ⊤ ⊤ (by simp) ≫
        (Scheme.Opens.topIso (⊤ : ((𝒯).obj U).Opens)).inv := by
    simp only [Scheme.Γ_map_op, Scheme.Hom.appLE, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv,
      Scheme.Hom.appTop]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (((𝒯).obj U).presheaf.map_comp _ _)
    exact congrArg ((𝒯).obj U).presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun f => ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv ≫ f).hom a)
    hcomp

/-- `𝓕_t ⊗ (L^{⊗ n})_t`, the module whose Euler characteristic is `twistedEuler L A t n`. -/
abbrev twistedFibreModule (L : Space.Modules.{u, u} B S hS D.X.1 D.X.2)
    [Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS D.X.1)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Space.smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).property L] (n : ℤ) :
    Space.Modules.{u, u} B S hS (A.fibreSpace t).1 (A.fibreSpace t).2 :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    (Space.smallEtaleRingedSite B S hS (A.fibreSpace t).1 (A.fibreSpace t).2).O).obj
      (A.fibreModule t)).obj
    ((Space.modulePullback B S hS (Space.baseChangeProjection D.f (A.pointTest t))).obj
      (Space.invertibleTensorPower B S hS D.X.1 D.X.2 L n))

/-- **Stacks 03DW over `κ(t)`**: the Euler characteristic of an associated module on the algebraic
space of a scheme `U` over `Spec κ(t)` is the Euler characteristic of the Zariski cohomology. -/
theorem eulerCharacteristicAlong_assocModule (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t)
    (G : ((𝒯).obj U).Modules) (hG : SheafOfModules.IsQuasicoherent G) :
    Space.eulerCharacteristicAlong B S hS (schemeSpace U).1 (schemeSpace U).2
        (A.testScheme.residueField t) (spaceFieldHom A t U s) ((assocModule U).obj G) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank (A.testScheme.residueField t)
        (cohomologyOverField (A.testScheme.residueField t) (structureMorphism A t U s) G i)
          : ℤ) := by
  refine (Space.eulerCharacteristicAlong_eq_finsum_rightDerived B S hS _ _ _ _ _).trans ?_
  congr 1
  funext i
  congr 2
  exact ((Space.representedCohomologyAssociatedModuleIsoAlong B S hS U
    (A.testScheme.residueField t) (spaceFieldHom A t U s) (zariskiFieldHom A t U s)
    (fieldHom_compatible A t U s) G hG i).toLinearEquiv.trans ULift.moduleEquiv).finrank_eq

/-- **Euler characteristic of a module on the fibre, through an identification with a scheme.**
If `e : U ≅ X_t` is compatible with the projections to `Spec κ(t)` and the pullback of a
quasi-coherent module `M` on `X_t` is the associated module of `G`, the étale Euler characteristic
of `M` is the Zariski Euler characteristic of `G`. -/
theorem eulerCharacteristicAlong_fibre_eq (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t)
    (e : schemeSpace U ≅ A.fibreSpace t)
    (he : e.inv.hom ≫ (schemeSpaceMap s).hom = (D.projection (A.pointTest t)).hom)
    (M : Space.Modules.{u, u} B S hS (A.fibreSpace t).1 (A.fibreSpace t).2)
    (hM : M.IsQuasicoherentOnSite)
    (G : ((𝒯).obj U).Modules) (hG : SheafOfModules.IsQuasicoherent G)
    (hiso : (Space.modulePullback B S hS e.hom).obj M ≅ (assocModule U).obj G) :
    Space.eulerCharacteristicAlong B S hS (A.fibreSpace t).1 (A.fibreSpace t).2
        (A.testScheme.residueField t) (A.fibreFieldHom t) M =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank (A.testScheme.residueField t)
        (cohomologyOverField (A.testScheme.residueField t) (structureMorphism A t U s) G i)
          : ℤ) := by
  have hc : Space.GlobalSectionRingHomsCompatible B S hS e.inv
      (Space.relativelyRepresentable_of_isAffineHom B S hS _
        (Space.isAffineHom_of_isIso e.inv.hom))
      (spaceFieldHom A t U s) (A.fibreFieldHom t) := by
    unfold Space.CoherentObject.fibreFieldHom
    rw [← he]
    exact Space.globalSectionRingHomsCompatible_globalSectionsRingHom B S hS e.inv _ _ _
  rw [← Space.eulerCharacteristicAlong_modulePullback_of_iso e _ _ _ hc _ hM,
    Space.eulerCharacteristicAlong_congr B S hS _ _ _ _ hiso]
  exact eulerCharacteristicAlong_assocModule A t U s G hG

/-- **S3a (generic form).**  If the fibre `X_t` is identified, compatibly with the projections to
`Spec κ(t)`, with the algebraic space of a scheme `U`, and `𝓕_t ⊗ (L^{⊗ n})_t` with the associated
module of a quasi-coherent `G` on `U`, then the étale-site twisted Euler characteristic is the
Zariski Euler characteristic of `G`. -/
theorem twistedEuler_eq_finsum_cohomologyOverField
    (L : Space.Modules.{u, u} B S hS D.X.1 D.X.2)
    [Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS D.X.1)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Space.smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).property L] (n : ℤ)
    (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t)
    (e : schemeSpace U ≅ A.fibreSpace t)
    (he : e.inv.hom ≫ (schemeSpaceMap s).hom = (D.projection (A.pointTest t)).hom)
    (hM : (twistedFibreModule A t L n).IsQuasicoherentOnSite)
    (G : ((𝒯).obj U).Modules) (hG' : SheafOfModules.IsQuasicoherent G)
    (hiso : (Space.modulePullback B S hS e.hom).obj (twistedFibreModule A t L n) ≅
      (assocModule U).obj G) :
    A.twistedEuler L t n =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank (A.testScheme.residueField t)
        (cohomologyOverField (A.testScheme.residueField t) (structureMorphism A t U s) G i)
          : ℤ) :=
  eulerCharacteristicAlong_fibre_eq A t U s e he _ hM G hG' hiso


/-- The pullback `L_t` of `L` to the fibre `X_t`. -/
abbrev fibreInvertible (L : Space.Modules.{u, u} B S hS D.X.1 D.X.2) :
    Space.Modules.{u, u} B S hS (A.fibreSpace t).1 (A.fibreSpace t).2 :=
  (Space.modulePullback B S hS (Space.baseChangeProjection D.f (A.pointTest t))).obj L

/-- `G ⊗ L''^{⊗ n}` on a scheme `U`. -/
abbrev schemeTwist (U : BigFppfOver B S hS) (G L'' : ((𝒯).obj U).Modules)
    [SheafOfModules.IsInvertible ((𝒯).obj U).presheaf ((𝒯).obj U).ringCatSheaf.2 L''] (n : ℤ) :
    ((𝒯).obj U).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨((𝒯).obj U).presheaf, Presheaf.isSheaf_of_isSheaf_comp _ ((𝒯).obj U).presheaf
      (forget₂ CommRingCat RingCat) ((𝒯).obj U).ringCatSheaf.2⟩).obj G).obj
    (Stacks.SheafOfModules.Invertible.tensorPower ((𝒯).obj U).presheaf
      ((𝒯).obj U).ringCatSheaf.2 L'' n)

/-- **S3a, twisted form.**  The fibre `X_t` is identified with the scheme `U`, `𝓕_t` with the
associated module of a quasi-coherent `G₀` and `L_t` with the associated module of an invertible
`L''`; then `χ(X_t, 𝓕_t ⊗ L_t^{⊗ n})` computed on the small étale site is the Zariski Euler
characteristic of `G₀ ⊗ L''^{⊗ n}` on `U`. -/
theorem twistedEuler_eq_finsum_cohomologyOverField_twist
    (L : Space.Modules.{u, u} B S hS D.X.1 D.X.2)
    [Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS D.X.1)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Space.smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).property L] (n : ℤ)
    (U : BigFppfOver B S hS) (s : U ⟶ A.pointScheme t)
    (e : schemeSpace U ≅ A.fibreSpace t)
    (he : e.inv.hom ≫ (schemeSpaceMap s).hom = (D.projection (A.pointTest t)).hom)
    (G₀ : ((𝒯).obj U).Modules) (hG₀ : SheafOfModules.IsQuasicoherent G₀)
    (hFiso : (Space.modulePullback B S hS e.hom).obj (A.fibreModule t) ≅
      (assocModule U).obj G₀)
    (L'' : ((𝒯).obj U).Modules)
    [hL'' : SheafOfModules.IsInvertible ((𝒯).obj U).presheaf ((𝒯).obj U).ringCatSheaf.2 L'']
    (hLiso : (assocModule U).obj L'' ≅ (Space.modulePullback B S hS e.hom).obj
      (fibreInvertible A t L)) :
    A.twistedEuler L t n =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank (A.testScheme.residueField t)
        (cohomologyOverField (A.testScheme.residueField t) (structureMorphism A t U s)
          (schemeTwist U G₀ L'' n) i) : ℤ) := by
  haveI hLt : Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS (A.fibreSpace t).1)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Space.smallEtaleRingedSite B S hS
        (A.fibreSpace t).1 (A.fibreSpace t).2).O).property (fibreInvertible A t L) :=
    Space.stacksIsInvertible_modulePullback_obj B S hS _ L
  haveI hLtR : Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS
      (schemeSpace U).1)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Space.smallEtaleRingedSite B S hS
        (schemeSpace U).1 (schemeSpace U).2).O).property
      ((Space.modulePullback B S hS e.hom).obj (fibreInvertible A t L)) :=
    Space.stacksIsInvertible_modulePullback_obj B S hS _ _
  haveI hLtY : Stacks.SheafOfModules.IsInvertible (Space.structurePresheaf B S hS (yoneda.obj U))
      (Stacks.SheafOfModules.Tensor.ringSheaf (Space.smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      ((Space.modulePullback B S hS e.hom).obj (fibreInvertible A t L)) := hLtR
  have h0 := Space.CoherentObject.twistedEuler_eq_fibreTensorPower L A t n
  have hqc : (Space.twistStep B S hS (A.fibreSpace t).1 (A.fibreSpace t).2 (fibreInvertible A t L)
      n (A.fibreModule t)).IsQuasicoherentOnSite := by
    have hF : (A.fibreModule t).IsQuasicoherentOnSite :=
      Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ _ A.quasicoherent
    exact Stacks.SheafOfModules.DerivedTensorProduct.isQuasicoherentOnSite_sheafTensor
      (X := Space.smallEtaleRingedSite B S hS (A.fibreSpace t).1 (A.fibreSpace t).2)
      (A.fibreModule t) _ hF
      (Space.isQuasicoherentOnSite_of_isInvertible B S hS (A.fibreSpace t) _
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
          (Space.isInvertible_invertibleTensorPower B S hS (A.fibreSpace t).1 (A.fibreSpace t).2
            (fibreInvertible A t L) n)))
  have hGq : SheafOfModules.IsQuasicoherent (schemeTwist U G₀ L'' n) :=
    _root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_tensorSheaf_of_isQuasicoherent _ _ _ hG₀
      (Scheme.Modules.isQuasicoherent_tensorPower_of_isInvertible _ n)
  refine h0.trans (eulerCharacteristicAlong_fibre_eq A t U s e he
    (Space.twistStep B S hS (A.fibreSpace t).1 (A.fibreSpace t).2 (fibreInvertible A t L) n
      (A.fibreModule t)) hqc (schemeTwist U G₀ L'' n) hGq ?_)
  exact Space.modulePullbackSheafTensorIso B S hS e.hom (A.fibreModule t)
      (Space.invertibleTensorPower B S hS (A.fibreSpace t).1 (A.fibreSpace t).2
        (fibreInvertible A t L) n) ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (Space.smallEtaleRingedSite B S hS (schemeSpace U).1 (schemeSpace U).2).O).obj
        ((Space.modulePullback B S hS e.hom).obj (A.fibreModule t))).mapIso
      (Space.modulePullbackInvertibleTensorPowerIso B S hS e.hom (fibreInvertible A t L) n) ≪≫
    Space.twistStepIso B S hS (schemeSpace U).1 (schemeSpace U).2
      ((Space.modulePullback B S hS e.hom).obj (fibreInvertible A t L)) n hFiso ≪≫
    (Space.representedAssociatedModuleTwistStepIso B S hS U L''
      ((Space.modulePullback B S hS e.hom).obj (fibreInvertible A t L)) hLiso n G₀).symm


/-- A cartesian square of the big fppf site gives a cartesian square of the algebraic spaces it
represents (general base `S`). -/
theorem isPullback_schemeSpaceMap_of_isPullback' {P X Y T : BigFppfOver B S hS}
    {a : P ⟶ X} {b : P ⟶ T} {c : X ⟶ Y} {d : T ⟶ Y} (H : IsPullback a b c d) :
    IsPullback (schemeSpaceMap a) (schemeSpaceMap b) (schemeSpaceMap c) (schemeSpaceMap d) := by
  refine IsPullback.of_map (ObjectProperty.ι _) ?_ ?_
  · exact ObjectProperty.hom_ext _ (by
      show yoneda.map a ≫ yoneda.map c = yoneda.map b ≫ yoneda.map d
      rw [← Functor.map_comp, ← Functor.map_comp, H.w])
  · exact H.map yoneda

theorem fibreSquare {P X₀ Y₀ : BigFppfOver B S hS} {q₁ : P ⟶ X₀} {q₂ : P ⟶ (A.pointTest t).left}
    {p₀ : X₀ ⟶ Y₀} {h₀ : (A.pointTest t).left ⟶ Y₀}
    (hP : IsPullback q₁ q₂ p₀ h₀) (eX : schemeSpace X₀ ≅ D.X) (eY : schemeSpace Y₀ ≅ D.Y)
    (hf : schemeSpaceMap p₀ ≫ eY.hom = eX.hom ≫ D.f)
    (hh : schemeSpaceMap h₀ ≫ eY.hom = (A.pointTest t).hom) :
    IsPullback (schemeSpaceMap q₁ ≫ eX.hom) (schemeSpaceMap q₂) D.f (A.pointTest t).hom :=
  (isPullback_schemeSpaceMap_of_isPullback' hP).of_iso (Iso.refl _) eX (Iso.refl _) eY
    (by simp) (by simp) hf (hh.trans (Category.id_comp _).symm)

/-- **The fibre square.**  If `X = h_{X₀}`, `Y = h_{Y₀}` and the test scheme is a scheme `T₀` over
`Y₀`, a cartesian square `P = X₀ ×_{Y₀} T₀` of the big site identifies `h_P` with the fibre
`X_T`, compatibly with the projection to `T`. -/
def fibreIso {P X₀ Y₀ : BigFppfOver B S hS} (q₁ : P ⟶ X₀) (q₂ : P ⟶ (A.pointTest t).left)
    (p₀ : X₀ ⟶ Y₀) (h₀ : (A.pointTest t).left ⟶ Y₀)
    (hP : IsPullback q₁ q₂ p₀ h₀) (eX : schemeSpace X₀ ≅ D.X) (eY : schemeSpace Y₀ ≅ D.Y)
    (hf : schemeSpaceMap p₀ ≫ eY.hom = eX.hom ≫ D.f)
    (hh : schemeSpaceMap h₀ ≫ eY.hom = (A.pointTest t).hom) :
    schemeSpace P ≅ A.fibreSpace t :=
  (fibreSquare A t hP eX eY hf hh).isoIsPullback _ _
    (AlgebraicSpaces.isPullback_fiberProduct B S hS D.f (A.pointTest t).hom)



theorem fibreIso_hom_projection {P X₀ Y₀ : BigFppfOver B S hS} {q₁ : P ⟶ X₀}
    {q₂ : P ⟶ (A.pointTest t).left} {p₀ : X₀ ⟶ Y₀} {h₀ : (A.pointTest t).left ⟶ Y₀}
    (hP : IsPullback q₁ q₂ p₀ h₀) (eX : schemeSpace X₀ ≅ D.X) (eY : schemeSpace Y₀ ≅ D.Y)
    (hf : schemeSpaceMap p₀ ≫ eY.hom = eX.hom ≫ D.f)
    (hh : schemeSpaceMap h₀ ≫ eY.hom = (A.pointTest t).hom) :
    (fibreIso A t q₁ q₂ p₀ h₀ hP eX eY hf hh).hom ≫ D.projection (A.pointTest t) = schemeSpaceMap q₂ :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

theorem fibreIso_inv_projection {P X₀ Y₀ : BigFppfOver B S hS} {q₁ : P ⟶ X₀}
    {q₂ : P ⟶ (A.pointTest t).left} {p₀ : X₀ ⟶ Y₀} {h₀ : (A.pointTest t).left ⟶ Y₀}
    (hP : IsPullback q₁ q₂ p₀ h₀) (eX : schemeSpace X₀ ≅ D.X) (eY : schemeSpace Y₀ ≅ D.Y)
    (hf : schemeSpaceMap p₀ ≫ eY.hom = eX.hom ≫ D.f)
    (hh : schemeSpaceMap h₀ ≫ eY.hom = (A.pointTest t).hom) :
    (fibreIso A t q₁ q₂ p₀ h₀ hP eX eY hf hh).inv.hom ≫ (schemeSpaceMap q₂).hom =
      (D.projection (A.pointTest t)).hom := by
  have h2 : (fibreIso A t q₁ q₂ p₀ h₀ hP eX eY hf hh).inv ≫ schemeSpaceMap q₂ =
      D.projection (A.pointTest t) :=
    (Iso.inv_comp_eq _).mpr (fibreIso_hom_projection A t hP eX eY hf hh).symm
  exact congrArg (fun k => k.hom) h2

end KLOS.Descent.Lnt.G3

end
