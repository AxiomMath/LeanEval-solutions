module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange
public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Basic
public import StacksFrontier.AlgebraicGeometry.Size.AlgebraicExtension
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapBirationalCurve
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurve

set_option maxSynthPendingDepth 3

/-!
# `Pic_{X/L}` is locally of finite type (descent from `L^sep`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor

universe w v u

namespace KLOS.MordellWeil.Jacobian.LFT

section Abstract

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (g : S' ⟶ S)

/-- If `F` is represented by `P` and `(Over.map g).op ⋙ F ≅ F'`, then `F'` is represented by the
base change `P ×_S S'`. -/
def representableByPullback {F : (Over S)ᵒᵖ ⥤ Type w} {P : Over S} (R : F.RepresentableBy P)
    {F' : (Over S')ᵒᵖ ⥤ Type w} (e : (Over.map g).op ⋙ F ≅ F') :
    F'.RepresentableBy ((Over.pullback g).obj P) where
  homEquiv {T} := ((Over.mapPullbackAdj g).homEquiv T P).symm.trans
    (R.homEquiv.trans (e.app (Opposite.op T)).toEquiv)
  homEquiv_comp {T T'} f x := by
    have h := e.hom.naturality f.op
    simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
    rw [R.homEquiv_comp]
    exact congrArg (fun φ => φ (R.homEquiv (((Over.mapPullbackAdj g).homEquiv T' P).symm x)))
      (congrArg ConcreteCategory.hom h) |>.trans rfl

end Abstract

section Main

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [(picardFunctor B hX hk fb).IsRepresentable]

include σ hσ in
/-- **`Pic_{X/L}` is locally of finite type** for a pointed curve over any field `L`: base change to
`L^sep`, where it is `Stacks.AbelMap.locallyOfFiniteType_picardScheme`, and descend. -/
theorem locallyOfFiniteType_picardSchemeOver :
    LocallyOfFiniteType (B.inclusion.map (picardSchemeOver B hX hk fb).hom) := by
  classical
  let L' := SeparableClosure L
  let g : Spec (.of L') ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L L'))
  have hk' : B.Contains (Spec (.of L')) :=
    schemeSizeBelow_spec_of_isAlgebraic B.aleph0_lt_cutoff L L' hk
  let X' : Scheme.{u} := pullback (B.inclusion.map fb) g
  let f' : X' ⟶ Spec (.of L') := pullback.snd (B.inclusion.map fb) g
  have hX' : B.Contains X' := Scheme.size_pullback_lt _ _ hX hk'
  let fb' : B.obj hX' ⟶ B.obj hk' := B.inclusion.preimage (X := B.obj hX') (Y := B.obj hk') f'
  have hfb' : B.inclusion.map fb' = f' := B.inclusion.map_preimage _
  let p : B.obj hX' ⟶ B.obj hX :=
    B.inclusion.preimage (X := B.obj hX') (Y := B.obj hX) (pullback.fst (B.inclusion.map fb) g)
  have hpm : B.inclusion.map p = pullback.fst (B.inclusion.map fb) g := B.inclusion.map_preimage _
  let gB : B.obj hk' ⟶ B.obj hk := B.inclusion.preimage (X := B.obj hk') (Y := B.obj hk) g
  have hgB : B.inclusion.map gB = g := B.inclusion.map_preimage _
  have hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
      (B.inclusion.map gB) := by
    rw [hpm, hfb', hgB]; exact IsPullback.of_hasPullback _ _
  have hC : IsCurve L' f' := isCurve_pullback_snd_of_smooth L L' (B.inclusion.map fb)
  have hsm : Smooth f' := inferInstance
  have hpr : IsProjectiveMorphism f' :=
    IsProjectiveMorphism.baseChange (IsProjectiveVariety.isProjective (k := L)) g
  have hprop : IsProper f' := inferInstance
  have : IsCurve L' (B.inclusion.map fb') := hfb' ▸ hC
  have : Smooth (B.inclusion.map fb') := hfb' ▸ hsm
  have : IsProper (B.inclusion.map fb') := hfb' ▸ hprop
  have : IsProjectiveVariety L' (B.inclusion.map fb') :=
    (isProjectiveVariety_iff _ _).2 ⟨inferInstance, hfb' ▸ hpr⟩
  have : IsSepClosed L' := inferInstance
  have : GeometricallyIrreducible (B.inclusion.map fb') :=
    Stacks.RigidifiedPicard.geometricallyIrreducible_of_isCurve_of_isSepClosed L' _
  obtain ⟨e⟩ := KLOS.MordellWeil.Jacobian.picardFunctor_baseChange_iso B hX hX' hk hk' fb fb' p gB hp
  let Rp := representableByPullback gB (picardFunctor B hX hk fb).representableBy e
  have : (picardFunctor B hX' hk' fb').IsRepresentable := Rp.isRepresentable
  let σ' : Spec (.of L') ⟶ X' := pullback.lift (g ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ]; simp)
  have hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _ := by
    rw [hfb']; exact pullback.lift_snd _ _ _
  have hlft := Stacks.AbelMap.locallyOfFiniteType_picardScheme B hX' hk' fb' σ' hσ'
    (Stacks.PicardFunctor.twistToNormalized_of_isSepClosed_of_isProjectiveVariety B hX' hk' fb')
  let P := picardSchemeOver B hX hk fb
  let P' := (Over.pullback gB).obj P
  let iso : picardSchemeOver B hX' hk' fb' ≅ P' :=
    (picardFunctor B hX' hk' fb').representableBy.uniqueUpToIso Rp
  have hw : B.inclusion.map iso.hom.left ≫ B.inclusion.map P'.hom =
      B.inclusion.map (picardSchemeOver B hX' hk' fb').hom := by
    rw [← Functor.map_comp, Over.w iso.hom]
  have hisoI : IsIso (B.inclusion.map iso.hom.left) :=
    inferInstanceAs (IsIso ((Over.forget _ ⋙ B.inclusion).mapIso iso).hom)
  have hP' : LocallyOfFiniteType (B.inclusion.map P'.hom) := by
    have : B.inclusion.map P'.hom =
        inv (B.inclusion.map iso.hom.left) ≫
          B.inclusion.map (picardSchemeOver B hX' hk' fb').hom := by
      rw [← hw]; simp
    rw [this]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hlft
  have hpb : IsPullback (B.inclusion.map (pullback.fst P.hom gB))
      (B.inclusion.map (pullback.snd P.hom gB)) (B.inclusion.map P.hom) (B.inclusion.map gB) :=
    (IsPullback.of_hasPullback P.hom gB).map B.inclusion
  rw [hgB] at hpb
  have hsnd : pullback.snd (B.inclusion.map P.hom) g =
      hpb.isoPullback.inv ≫ B.inclusion.map P'.hom := by
    rw [Iso.eq_inv_comp]; exact hpb.isoPullback_hom_snd
  have : LocallyOfFiniteType (pullback.snd (B.inclusion.map P.hom) g) := by
    rw [hsnd]; exact MorphismProperty.comp_mem _ _ _ inferInstance hP'
  exact AlgebraicGeometry.locallyOfFiniteType_of_faithfullyFlat_baseChange (R := L) (S := L') (B.inclusion.map P.hom) this

end Main

end KLOS.MordellWeil.Jacobian.LFT

end
