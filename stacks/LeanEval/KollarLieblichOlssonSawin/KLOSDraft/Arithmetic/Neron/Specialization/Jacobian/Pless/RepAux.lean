module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Sheaf
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardLFT
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Compat.FunctorToTypes

set_option maxSynthPendingDepth 3

/-!
# Group structure on the representing object of `Pic⁰_{C/K}` (point-free)

If `W` represents the degree-zero functor `F⁰ = degZeroFunctor` (on the big fppf site over `K`), then
`W` is a group object (`GrpObj.ofRepresentableBy`), its image `J` in schemes over `K` is a group
scheme, and `Hom(T, J) ≃+ F⁰(T)` naturally in `T` (as for `jacobianGrp`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]

/-- Restriction of degree-zero points along a morphism of test schemes, as a homomorphism. -/
def degZeroMap {T T' : BigFppfOver B (Spec (CommRingCat.of K)) hk} (g : T' ⟶ T) :
    degZeroSubgroup B hX hk fb T →+ degZeroSubgroup B hX hk fb T' where
  toFun x := ⟨(picardFunctor B hX hk fb).map g.op x.1, IsDegZero.map B hX hk fb g x.2⟩
  map_zero' := Subtype.ext (picardFunctor_map_zero B hX hk fb g)
  map_add' x y := Subtype.ext (picardFunctor_map_add B hX hk fb g x.1 y.1)

/-- `F⁰` as a presheaf of groups (written multiplicatively). -/
def degZeroGrpFunctor : (BigFppfOver B (Spec (CommRingCat.of K)) hk)ᵒᵖ ⥤ GrpCat.{u + 1} where
  obj T := GrpCat.of (Multiplicative (degZeroSubgroup B hX hk fb T.unop))
  map {T T'} g := GrpCat.ofHom (degZeroMap B hX hk fb g.unop).toMultiplicative
  map_id T := by
    ext x
    exact Subtype.ext (FunctorToTypes.map_id_apply (picardFunctor B hX hk fb) _)
  map_comp g g' := by
    ext x
    exact Subtype.ext (FunctorToTypes.map_comp_apply (picardFunctor B hX hk fb) g g' _)

/-- The underlying presheaf of sets of `degZeroGrpFunctor` is `degZeroFunctor`. -/
def degZeroGrpFunctorForgetIso :
    degZeroGrpFunctor B hX hk fb ⋙ forget GrpCat ≅ degZeroFunctor B hX hk fb :=
  NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := fun x => Multiplicative.toAdd x
      invFun := fun y => Multiplicative.ofAdd y
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    (fun _ => rfl)

variable {B hX hk fb}
variable (W : BigFppfOver B (Spec (CommRingCat.of K)) hk)
  (rep : (degZeroFunctor B hX hk fb).RepresentableBy W)

/-- `F⁰` represented by `W`, as a group presheaf. -/
def degZeroGrpRepresentableBy :
    (degZeroGrpFunctor B hX hk fb ⋙ forget GrpCat).RepresentableBy W :=
  rep.ofIso (degZeroGrpFunctorForgetIso B hX hk fb).symm

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
/-- The group object structure on the representing object `W` of `F⁰`. -/
@[instance_reducible]
def degZeroGrpObj : GrpObj W :=
  GrpObj.ofRepresentableBy _ (degZeroGrpFunctor B hX hk fb) (degZeroGrpRepresentableBy W rep)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
/-- Morphisms of test schemes into `W` are degree-zero points, as groups. -/
def degZeroHomAddEquiv (T : BigFppfOver B (Spec (CommRingCat.of K)) hk) :
    letI := degZeroGrpObj W rep
    Additive (T ⟶ W) ≃+ degZeroSubgroup B hX hk fb T :=
  letI := degZeroGrpObj W rep
  AddEquiv.mk' (Additive.toMul.trans ((degZeroGrpRepresentableBy W rep).homEquiv'.trans
      (Multiplicative.toAdd : Multiplicative (degZeroSubgroup B hX hk fb T) ≃ _)))
    (fun ψ ψ' => by
      change Multiplicative.toAdd ((degZeroGrpRepresentableBy W rep).homEquiv'
        (CartesianMonoidalCategory.lift ψ.toMul ψ'.toMul ≫
          (degZeroGrpRepresentableBy W rep).homEquiv'.symm
            ((degZeroGrpRepresentableBy W rep).homEquiv'
                (CartesianMonoidalCategory.fst _ _) *
              (degZeroGrpRepresentableBy W rep).homEquiv'
                (CartesianMonoidalCategory.snd _ _)))) = _
      rw [Functor.RepresentableBy.homEquiv'_comp, Equiv.apply_symm_apply, map_mul,
        ← Functor.RepresentableBy.homEquiv'_comp, ← Functor.RepresentableBy.homEquiv'_comp,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
      rfl)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
theorem degZeroHomAddEquiv_comp {T T' : BigFppfOver B (Spec (CommRingCat.of K)) hk} (g : T' ⟶ T)
    (ψ : T ⟶ W) :
    letI := degZeroGrpObj W rep
    degZeroHomAddEquiv W rep T' (Additive.ofMul (g ≫ ψ)) =
      degZeroMap B hX hk fb g (degZeroHomAddEquiv W rep T (Additive.ofMul ψ)) :=
  Subtype.ext (congrArg (fun x => (Multiplicative.toAdd x).1)
    ((degZeroGrpRepresentableBy W rep).homEquiv_comp g ψ))

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- The Jacobian-to-be: the image of `W` in schemes over `K`, a group scheme. -/
def degZeroJ : Grp (Over (Spec (CommRingCat.of K))) :=
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion B (Spec (CommRingCat.of K)) hk
  letI := degZeroGrpObj W rep
  (Over.post B.inclusion).mapGrp.obj (Grp.mk W)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- Morphisms from a test scheme to `J` are degree-zero points of the Picard functor, as groups. -/
def degZeroJHomAddEquiv (T : BigFppfOver B (Spec (CommRingCat.of K)) hk) :
    Additive ((Over.post (X := B.obj hk) B.inclusion).obj T ⟶ (degZeroJ W rep).X) ≃+
      degZeroSubgroup B hX hk fb T :=
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion B (Spec (CommRingCat.of K)) hk
  letI := degZeroGrpObj W rep
  letI : GrpObj ((Over.post (X := B.obj hk) B.inclusion).obj W) := (degZeroJ W rep).grp
  ((fullyFaithful_overPost_bigFppfInclusion B (Spec (CommRingCat.of K)) hk).homMulEquiv
    (X := T) (M := W)).symm.toAdditive.trans (degZeroHomAddEquiv W rep T)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
theorem degZeroJHomAddEquiv_comp {T T' : BigFppfOver B (Spec (CommRingCat.of K)) hk} (g : T' ⟶ T)
    (ψ : (Over.post (X := B.obj hk) B.inclusion).obj T ⟶
      (Over.post (X := B.obj hk) B.inclusion).obj W) :
    degZeroJHomAddEquiv W rep T'
        (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map g ≫ ψ)) =
      degZeroMap B hX hk fb g (degZeroJHomAddEquiv W rep T (Additive.ofMul ψ)) := by
  let hF := fullyFaithful_overPost_bigFppfInclusion B (Spec (CommRingCat.of K)) hk
  have hpre : hF.preimage ((Over.post (X := B.obj hk) B.inclusion).map g ≫ ψ) =
      g ≫ hF.preimage ψ :=
    hF.map_injective (by rw [hF.map_preimage, Functor.map_comp, hF.map_preimage])
  change degZeroHomAddEquiv W rep T'
      (Additive.ofMul (hF.preimage ((Over.post (X := B.obj hk) B.inclusion).map g ≫ ψ))) =
    degZeroMap B hX hk fb g
      (degZeroHomAddEquiv W rep T (Additive.ofMul (hF.preimage ψ)))
  rw [hpre]
  exact degZeroHomAddEquiv_comp W rep g _


section BaseChange

open KLOS.MordellWeil.Weak.Spreading

/-- Transport of the abelian-variety property along an isomorphism of the underlying schemes
compatible with the structure morphisms. -/
theorem isProperVariety_geometricallyIntegral_of_iso {K₀ : Type u} [Field K₀] {Y Z : Scheme.{u}}
    (a : Y ⟶ Spec (CommRingCat.of K₀)) (b : Z ⟶ Spec (CommRingCat.of K₀)) (e : Y ≅ Z)
    (h : e.hom ≫ b = a) [IsProperVariety K₀ b] [GeometricallyIntegral b] :
    IsProperVariety K₀ a ∧ GeometricallyIntegral a := by
  subst h
  haveI : IsIntegral Z := (inferInstance : IsProperVariety K₀ b).toIsVariety.toIsIntegral
  haveI : Nonempty Y := ⟨e.inv.base (Classical.arbitrary ↥Z)⟩
  haveI : IsIntegral Y := isIntegral_of_isOpenImmersion e.hom
  have hG : GeometricallyIntegral (e.hom ≫ b) :=
    ⟨MorphismProperty.RespectsIso.precomp (geometrically @IsIntegral) e.hom b
      (GeometricallyIntegral.geometrically_isIntegral)⟩
  exact ⟨@IsProperVariety.mk K₀ _ _ _ (@IsVariety.mk K₀ _ _ _ _ _ _ _) _, hG⟩

variable {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K']
  {X' : Scheme.{u}} (hX' : B.Contains X') (hk' : B.Contains (Spec (CommRingCat.of K')))
  (fb' : B.obj hX' ⟶ B.obj hk') (g : B.obj hk' ⟶ B.obj hk)
  [IsCurve K' (B.inclusion.map fb')] [GeometricallyIrreducible (B.inclusion.map fb')]
  [Smooth (B.inclusion.map fb')] [IsProper (B.inclusion.map fb')]
  [IsProjectiveVariety K' (B.inclusion.map fb')]
  (σ' : Spec (CommRingCat.of K') ⟶ X') (hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _)
  [(picardFunctor B hX' hk' fb').IsRepresentable]

/-- **The base change `J_{K'}` of the point-free Jacobian is proper and geometrically integral**:
`J_{K'}` represents the degree-zero functor of the pointed curve `C_{K'}` (by `e`), hence is
isomorphic to `Pic⁰_{C_{K'}/K'}`, which is an abelian variety (PIC-2). -/
theorem pullback_degZeroJ_props
    (e : (Over.map g).op ⋙ degZeroFunctor B hX hk fb ≅
      (curveDegreeSubfunctor B hX' hk' fb' σ' hσ' 0).toFunctor)
    (g₁ : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K)) (hg₁ : B.inclusion.map g = g₁) :
    IsProperVariety K' (pullback.snd (degZeroJ W rep).X.hom g₁) ∧
      GeometricallyIntegral (pullback.snd (degZeroJ W rep).X.hom g₁) := by
  subst hg₁
  obtain ⟨p1, p2, p3⟩ := KLOS.MordellWeil.Jacobian.picardDegreeZero_proper_smooth_integral
    B hX' hk' fb' σ' hσ'
  have hAV := isAbelianVariety_picardDegreeZero B hX' hk' fb' σ' hσ' p1 p2 p3
  haveI : IsProperVariety K' (B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom) :=
    hAV.toIsProperVariety
  haveI : GeometricallyIntegral (B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom) :=
    hAV.toGeometricallyIntegral
  let Rp := KLOS.MordellWeil.Jacobian.LFT.representableByPullback g rep e
  let iso := (degreeComponentRepresentableBy B hX' hk' fb' σ' hσ' 0).uniqueUpToIso Rp
  let P' := (Over.pullback g).obj W
  have hpb : IsPullback (B.inclusion.map (pullback.fst W.hom g))
      (B.inclusion.map (pullback.snd W.hom g)) (B.inclusion.map W.hom) (B.inclusion.map g) :=
    (IsPullback.of_hasPullback W.hom g).map B.inclusion
  let e0 : pullback (B.inclusion.map W.hom) (B.inclusion.map g) ≅
      B.inclusion.obj (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).left :=
    hpb.isoPullback.symm ≪≫ (B.inclusion.mapIso ((Over.forget _).mapIso iso.symm))
  refine isProperVariety_geometricallyIntegral_of_iso _
    (B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom) e0 ?_
  have hw : B.inclusion.map iso.inv.left ≫
      B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom =
      B.inclusion.map (pullback.snd W.hom g) := by
    rw [← Functor.map_comp]
    exact congrArg B.inclusion.map (Over.w iso.inv)
  have h1 : e0.hom ≫ B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom =
      hpb.isoPullback.inv ≫ (B.inclusion.map iso.inv.left ≫
        B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom) := by
    simp only [e0, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rfl
  have h2 := (h1.trans (congrArg (hpb.isoPullback.inv ≫ ·) hw)).trans hpb.isoPullback_inv_snd
  exact h2

end BaseChange

end KLOS.Neron.Spec.Pless

end
