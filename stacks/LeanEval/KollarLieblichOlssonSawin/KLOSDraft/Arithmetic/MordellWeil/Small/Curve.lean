module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PicardShrink
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.SmashPowerSymmetricPower
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

set_option maxSynthPendingDepth 3

/-!
# Bridge: smooth projective geometrically connected curves (node B0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Small

theorem geomIrred_of_smooth_connected {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of K)) (h1 : SmoothOfRelativeDimension 1 f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) : GeometricallyIrreducible f := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  rw [GeometricallyIrreducible.eq_geometrically,
    geometrically_iff_of_isClosedUnderIsomorphisms]
  intro L _ y
  have : ConnectedSpace (pullback f y : Scheme.{u}) := h3 L y
  have : IsIntegral (pullback f y) :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (pullback.snd f y)
  infer_instance

theorem curve_instances' (K : Type u) [Field K] (C : Scheme.{u}) (f : C ⟶ Spec (.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    IsCurve K f ∧ IsProper f ∧ Smooth f ∧ GeometricallyIrreducible f ∧
      IsProjectiveVariety K f := by
  have hg := geomIrred_of_smooth_connected f h1 h3
  have hs : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hp : IsProper f := isProper_of_isProjectiveMorphism f h2
  have : SmoothOfRelativeDimension 1 f := h1
  have hc : IsCurve K f := Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one f
  refine ⟨hc, hp, hs, hg, ?_⟩
  exact { toIsVariety := hc.toIsVariety, isProjective := h2 }

theorem baseChange_hyps' {K L : Type u} [Field K] [Field L] [Algebra K L] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of K)) (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    SmoothOfRelativeDimension 1
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ∧
      IsProjectiveMorphism (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ∧
      KLOS.Neron.GeomConnectedFibres
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  refine ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) h1,
    IsProjectiveMorphism.baseChange h2 _, ?_⟩
  intro L' _ y
  set g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have P1 := IsPullback.of_hasPullback f g
  have P2 := IsPullback.of_hasPullback (pullback.snd f g) y
  have P3 : IsPullback (pullback.fst (pullback.snd f g) y ≫ pullback.fst f g)
      (pullback.snd (pullback.snd f g) y) f (y ≫ g) := by
    exact P2.paste_horiz P1
  have h := h3 L' (y ≫ g)
  have e := P3.isoPullback
  exact (e.hom.homeomorph.symm.surjective).connectedSpace e.hom.homeomorph.symm.continuous

theorem nonempty_picardGroup_addEquiv' (X : Scheme.{u}) :
    Nonempty (X.picardGroup ≃+ schemePicard X) :=
  ⟨Stacks.SheafOfModules.picardGroupShrinkAddEquiv X.presheaf (AlgebraicGeometry.SmallEtale.zariskiStructureIsSheaf X)⟩

end KLOS.MordellWeil.Small

end
