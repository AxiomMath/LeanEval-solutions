module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbPoints
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveHilbertModelReading
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.PushforwardUnitBaseChange

set_option maxSynthPendingDepth 3

/-!
# Module identifications on the fibre of the Hilbert family (S3c1)

Pieces of `hilbFibre_data`; the pushforward of the structure sheaf of a closed subspace
`Z = range (h_i ≫ β)` of an algebraic space `W ≅ h_{Ũ}` is, pulled back along `β`, the
direct image of `𝒪_{h_{Z}}` along `h_i` (adapted from
`AlgebraicGeometry.ProjectiveHilbertModelReading.yReadingPushforwardStructureSheafIso`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

open AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

/-- The inverse image along an isomorphism of a direct image along it is the module. -/
def modulePullbackPushforwardIso {X Y : AlgebraicSpaces B S hS} (φ : X ≅ Y)
    (N : Space.Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS φ.hom).obj ((modulePushforward B S hS φ.hom).obj N) ≅ N :=
  ((modulePushforwardInvIsoModulePullback B S hS φ).app _).symm ≪≫
    (modulePushforwardCompIso B S hS φ.hom φ.inv).app N ≪≫
    (modulePushforwardIdIsoOfEq B S hS _ φ.hom_inv_id).app N

/-- **`β^* (i_*𝒪_Z) ≅ h_{i *} 𝒪`**: for `W ≅ h_{Ũ}` and `Z ⊆ W` the image of a closed immersion
`i : Uz ⟶ Ũ`, the pullback to `h_Ũ` of `pushforwardStructureSheaf W Z` is the direct image of
the structure sheaf of `h_{Uz}` along `h_i`. -/
def pullbackPushforwardStructureSheafIso {Ut Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    [IsClosedImmersion ((𝒯).map i)] {W : AlgebraicSpaces B S hS} (β : schemeSpace Ut ≅ W)
    (hZc : IsClosedSubspace B S hS (Subfunctor.range (yoneda.map i ≫ β.hom.hom))) :
    (modulePullback B S hS β.hom).obj
        (pushforwardStructureSheaf B S hS W
          ⟨Subfunctor.range (yoneda.map i ≫ β.hom.hom), hZc⟩) ≅
      (modulePushforward B S hS (representedSpaceMap B S hS i)).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace Uz))) := by
  set m := yoneda.map i ≫ β.hom.hom with hm
  haveI : Mono (yoneda.map i) := by
    have : Mono i := (𝒯).mono_of_mono_map inferInstance
    infer_instance
  have hβ : IsIso β.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map β.hom))
  haveI hmb : Mono β.hom.hom := @IsIso.mono_of_iso _ _ _ _ _ hβ
  haveI hmi : Mono (yoneda.map i) := by
    have : Mono i := (𝒯).mono_of_mono_map inferInstance
    infer_instance
  haveI : Mono m := @mono_comp _ _ _ _ _ (yoneda.map i) hmi β.hom.hom hmb
  haveI hiso : IsIso (Subfunctor.toRange m) := Subfunctor.instIsIsoFunctorTypeToRangeOfMono m
  let RA : AlgebraicSpaces B S hS := schemeSpace Uz
  let ZA : AlgebraicSpaces B S hS := ⟨(Subfunctor.range m).toFunctor, hZc.1⟩
  let ef : RA ≅ ZA :=
    { hom := ObjectProperty.homMk (Subfunctor.toRange m)
      inv := ObjectProperty.homMk (@inv _ _ _ _ (Subfunctor.toRange m) hiso)
      hom_inv_id := ObjectProperty.hom_ext _ (@IsIso.hom_inv_id _ _ _ _ (Subfunctor.toRange m) hiso)
      inv_hom_id := ObjectProperty.hom_ext _ (@IsIso.inv_hom_id _ _ _ _ (Subfunctor.toRange m) hiso) }
  have h1 : ef.hom ≫ subspaceInclusion B S hS W ⟨Subfunctor.range m, hZc⟩ =
        representedSpaceMap B S hS i ≫ β.hom :=
    ObjectProperty.hom_ext _ (Subfunctor.toRange_ι m)
  let P1 : pushforwardStructureSheaf B S hS W ⟨Subfunctor.range m, hZc⟩ ≅
      (modulePushforward B S hS β.hom).obj
        ((modulePushforward B S hS (representedSpaceMap B S hS i)).obj
          (SheafOfModules.unit (structureRingSheaf B S hS RA))) :=
    (modulePushforward B S hS (subspaceInclusion B S hS W ⟨Subfunctor.range m, hZc⟩)).mapIso
        (@asIso _ _ _ _ _ (isIso_structureProjectionOfHom B S hS ef)) ≪≫
      (modulePushforwardCompIso B S hS ef.hom _).app _ ≪≫
      eqToIso (congrArg (fun k => (modulePushforward B S hS k).obj
        (SheafOfModules.unit (structureRingSheaf B S hS RA))) h1) ≪≫
      ((modulePushforwardCompIso B S hS (representedSpaceMap B S hS i) β.hom).app _).symm
  exact (modulePullback B S hS β.hom).mapIso P1 ≪≫ modulePullbackPushforwardIso β _

/-- **Stacks 03DX for `i_* 𝒪`**: the direct image along `h_i` of the structure sheaf of `h_{Uz}` is
the associated module of the direct image `i_* 𝒪_{Uz}` along the affine morphism `i`. -/
def pushforwardUnitAssocIso {Ut Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    [IsAffineHom ((𝒯).map i)] :
    (modulePushforward B S hS (representedSpaceMap B S hS i)).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace Uz))) ≅
      (assocModule Ut).obj ((Scheme.Modules.pushforward ((𝒯).map i)).obj
        (SheafOfModules.unit ((𝒯).obj Uz).ringCatSheaf)) :=
  haveI : IsAffineHom
      (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) i.left) :=
    inferInstanceAs (IsAffineHom ((𝒯).map i))
  (@asIso _ _ _ _ _ (Space.isIso_representedAssociatedModule_structureProjection_target B S hS i)).symm

/-- The inverse image along `h_q` of the associated module of `F` is the associated module of
`q^* F`. -/
def pullbackAssocIso {P Ut : BigFppfOver B S hS} (q : P ⟶ Ut)
    (F : ((𝒯).obj Ut).Modules) :
    (modulePullback B S hS (schemeSpaceMap q)).obj ((assocModule Ut).obj F) ≅
      (assocModule P).obj ((Scheme.Modules.pullback ((𝒯).map q)).obj F) :=
  Space.representedAssociatedModulePullbackIso B S hS q
    (Space.relativelyRepresentable_yoneda_map B S hS q) F

/-- Base change of `h_{i *} 𝒪` along `h_q`: the associated module of `j_* 𝒪_{Z_t}`. -/
def pullbackPushforwardUnitAssocIso {P Ut Uz : BigFppfOver B S hS} (q : P ⟶ Ut) (i : Uz ⟶ Ut)
    [IsAffineHom ((𝒯).map i)] {Zt : Scheme.{u}} (j : Zt ⟶ (𝒯).obj P) (gt : Zt ⟶ (𝒯).obj Uz)
    (hsq : IsPullback j gt ((𝒯).map q) ((𝒯).map i)) :
    (modulePullback B S hS (schemeSpaceMap q)).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace Uz)) |> fun u =>
          (modulePushforward B S hS (representedSpaceMap B S hS i)).obj u) ≅
      (assocModule P).obj ((Scheme.Modules.pushforward j).obj
        (SheafOfModules.unit Zt.ringCatSheaf)) :=
  (modulePullback B S hS (schemeSpaceMap q)).mapIso (pushforwardUnitAssocIso i) ≪≫
    pullbackAssocIso q _ ≪≫
    (assocModule P).mapIso (pullbackPushforwardUnitIso hsq)

/-- Pullbacks along two factorisations of the same morphism. -/
def pullbackCompOfEq {X Y Z W : AlgebraicSpaces B S hS} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ W)
    (d : W ⟶ Z) (h : a ≫ b = c ≫ d) (N : Space.Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS a).obj ((modulePullback B S hS b).obj N) ≅
      (modulePullback B S hS c).obj ((modulePullback B S hS d).obj N) :=
  (modulePullbackCompIso B S hS a b).app N ≪≫
    eqToIso (congrArg (fun k => (modulePullback B S hS k).obj N) h) ≪≫
    ((modulePullbackCompIso B S hS c d).app N).symm

/-- **The fibre module, generic form.**  `X_t → W` with `P → X_t` an isomorphism so that the
composite is `h_q ≫ β`, `β : h_Ũ ≅ W`, `Z ⊆ W` the image of the closed immersion `i`, and `Z_t` the
base change of `Z` along `q`: the pullback to `h_P` of `i_*𝒪_Z` is the associated module of
`j_*𝒪_{Z_t}`. -/
def pullbackFibreModuleIso {P Ut Uz : BigFppfOver B S hS} (q : P ⟶ Ut) (i : Uz ⟶ Ut)
    [IsClosedImmersion ((𝒯).map i)] {Zt : Scheme.{u}} (j : Zt ⟶ (𝒯).obj P)
    (gt : Zt ⟶ (𝒯).obj Uz) (hsq : IsPullback j gt ((𝒯).map q) ((𝒯).map i))
    {W Xt : AlgebraicSpaces B S hS} (β : schemeSpace Ut ≅ W) (e : schemeSpace P ⟶ Xt)
    (rel : Xt ⟶ W) (hψ : e ≫ rel = schemeSpaceMap q ≫ β.hom)
    (hZc : IsClosedSubspace B S hS (Subfunctor.range (yoneda.map i ≫ β.hom.hom))) :
    (modulePullback B S hS e).obj ((modulePullback B S hS rel).obj
        (pushforwardStructureSheaf B S hS W
          ⟨Subfunctor.range (yoneda.map i ≫ β.hom.hom), hZc⟩)) ≅
      (assocModule P).obj ((Scheme.Modules.pushforward j).obj
        (SheafOfModules.unit Zt.ringCatSheaf)) :=
  haveI : IsAffineHom ((𝒯).map i) := inferInstance
  pullbackCompOfEq e rel (schemeSpaceMap q) β.hom hψ _ ≪≫
    (modulePullback B S hS (schemeSpaceMap q)).mapIso
      (pullbackPushforwardStructureSheafIso i β hZc) ≪≫
    pullbackPushforwardUnitAssocIso q i j gt hsq

end KLOS.Descent.Lnt.G3

end
