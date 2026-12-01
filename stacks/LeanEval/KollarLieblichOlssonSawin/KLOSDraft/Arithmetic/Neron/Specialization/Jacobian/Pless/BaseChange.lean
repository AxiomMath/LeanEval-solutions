module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.StructureSheaf

set_option maxSynthPendingDepth 3

/-!
# The base change isomorphism of Picard functors, compatible with `toPicardFunctorHom`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite
open KLOS.MordellWeil.Jacobian

universe u

namespace KLOS.Neron.Spec.Pless

variable (B : BigFppfSite.{u}) {X X' S S' : Scheme.{u}} (hX : B.Contains X)
  (hX' : B.Contains X') (hS : B.Contains S) (hS' : B.Contains S')
  (fb : B.obj hX ⟶ B.obj hS) (fb' : B.obj hX' ⟶ B.obj hS')
  (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hS' ⟶ B.obj hS)
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))

/-- The base change isomorphism of Picard functors (explicit version of
`picardFunctor_baseChange_iso`). -/
def bcIso : (Over.map g).op ⋙ picardFunctor B hX hS fb ≅ picardFunctor B hX' hS' fb' :=
  ((sheafifyWhiskerIso (BigFppfOver.topology B S' hS') (BigFppfOver.topology B S hS)
    (Over.map g) (picardPresheaf B hX hS fb)).symm ≪≫
    ((sheafification (BigFppfOver.topology B S' hS') _).mapIso
      (picardPresheafBaseChangeIso B hX hX' hS hS' fb fb' p g hp)).symm)

section Compat

variable {C : Type _} [Category C] {D : Type _} [Category D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (H : C ⥤ D)
  [H.IsContinuous J K] [H.IsCocontinuous J K]
  [HasWeakSheafify J (Type (u + 1))] [HasWeakSheafify K (Type (u + 1))]
  [J.WEqualsLocallyBijective (Type (u + 1))] [K.WEqualsLocallyBijective (Type (u + 1))]
  (P : Dᵒᵖ ⥤ Type (u + 1))

theorem toSheafify_sheafifyWhiskerIso_hom :
    toSheafify J (H.op ⋙ P) ≫ (sheafifyWhiskerIso J K H P).hom =
      Functor.whiskerLeft H.op (toSheafify K P) := by
  unfold sheafifyWhiskerIso
  exact toSheafify_sheafifyLift _ _ _

end Compat

theorem bcIso_hom_eq :
    (bcIso B hX hX' hS hS' fb fb' p g hp).hom =
      (sheafifyWhiskerIso (BigFppfOver.topology B S' hS') (BigFppfOver.topology B S hS)
        (Over.map g) (picardPresheaf B hX hS fb)).inv ≫
      sheafifyMap (BigFppfOver.topology B S' hS')
        (picardPresheafBaseChangeIso B hX hX' hS hS' fb fb' p g hp).inv := rfl

/-- **The base change isomorphism is compatible with `toPicardFunctor`**: it intertwines the
sheafification units, through the presheaf-level identification `Pic(X'_{T'}) = Pic(X_{T'})`. -/
theorem whiskerLeft_toPicardFunctor_bcIso_hom :
    Functor.whiskerLeft (Over.map g).op (toPicardFunctor B hX hS fb) ≫
        (bcIso B hX hX' hS hS' fb fb' p g hp).hom =
      (picardPresheafBaseChangeIso B hX hX' hS hS' fb fb' p g hp).inv ≫
        toPicardFunctor B hX' hS' fb' := by
  have hW := toSheafify_sheafifyWhiskerIso_hom (BigFppfOver.topology B S' hS')
    (BigFppfOver.topology B S hS) (Over.map g) (picardPresheaf B hX hS fb)
  rw [bcIso_hom_eq]
  have h1 : Functor.whiskerLeft (Over.map g).op (toSheafify (BigFppfOver.topology B S hS)
        (picardPresheaf B hX hS fb)) ≫
      (sheafifyWhiskerIso (BigFppfOver.topology B S' hS') (BigFppfOver.topology B S hS)
        (Over.map g) (picardPresheaf B hX hS fb)).inv =
      toSheafify (BigFppfOver.topology B S' hS') ((Over.map g).op ⋙ picardPresheaf B hX hS fb) := by
    rw [Iso.comp_inv_eq]
    exact hW.symm
  erw [← Category.assoc, h1]
  exact (toSheafify_naturality (BigFppfOver.topology B S' hS')
    (picardPresheafBaseChangeIso B hX hX' hS hS' fb fb' p g hp).inv).symm

/-- Element form of the compatibility. -/
theorem bcIso_hom_app_toPicardFunctorHom (T' : BigFppfOver B S' hS')
    (y : picardAt B hX hS fb ((Over.map g).obj T')) :
    (bcIso B hX hX' hS hS' fb fb' p g hp).hom.app (op T')
        (toPicardFunctorHom B hX hS fb ((Over.map g).obj T') y) =
      toPicardFunctorHom B hX' hS' fb' T'
        ((picardEquivOfIso (baseChangeIso B hX hX' hS hS' fb fb' p g hp T')).symm y) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (whiskerLeft_toPicardFunctor_bcIso_hom B hX hX' hS hS' fb fb' p g hp)
      (op T')) y

end KLOS.Neron.Spec.Pless

end
