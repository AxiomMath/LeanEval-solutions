module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange

set_option maxSynthPendingDepth 3

/-!
# Plumbing: a curve over `L` pulled back along `Spec L'' ⟶ Spec L`

For an abstract pullback square `IsPullback p fb' fb (Spec.map (algebraMap L L''))` we derive
that `fb'` is a smooth projective geometrically irreducible curve over `L''` as soon as `fb` is
one over `L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {L L'' : Type u} [Field L] [Field L''] [Algebra L L'']
  {X X'' : Scheme.{u}} {fb : X ⟶ Spec (.of L)} {fb'' : X'' ⟶ Spec (.of L'')} {p : X'' ⟶ X}

theorem isPullback_iso_pullback (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L'')))) :
    hp.isoPullback.hom ≫ pullback.snd fb (Spec.map (CommRingCat.ofHom (algebraMap L L''))) =
      fb'' := by
  simp

theorem isCurve_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    [IsCurve L fb] [GeometricallyIrreducible fb] [Smooth fb] : IsCurve L'' fb'' := by
  have hC := isCurve_pullback_snd_of_smooth L L'' fb
  have h := isPullback_iso_pullback hp
  set e := hp.isoPullback
  have hC' : IsCurve L'' (e.hom ≫ pullback.snd fb (Spec.map (CommRingCat.ofHom (algebraMap L L'')))) := by
    have : IsIntegral (pullback fb (Spec.map (CommRingCat.ofHom (algebraMap L L'')))) :=
      hC.toIsVariety.toIsIntegral
    have : IsIntegral X'' := IsIntegral.of_isIso e.inv
    have : IsVariety L'' (e.hom ≫ pullback.snd fb (Spec.map (CommRingCat.ofHom (algebraMap L L'')))) := {}
    refine ⟨?_⟩
    exact (IsHomeomorph.topologicalKrullDim_eq _ e.schemeIsoToHomeo.isHomeomorph).trans
      hC.topologicalKrullDim_eq_one
  rwa [h] at hC'

theorem geometricallyIrreducible_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    [GeometricallyIrreducible fb] : GeometricallyIrreducible fb'' :=
  MorphismProperty.of_isPullback hp inferInstance

theorem smooth_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    [Smooth fb] : Smooth fb'' :=
  MorphismProperty.of_isPullback hp inferInstance

theorem isProper_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    [IsProper fb] : IsProper fb'' :=
  MorphismProperty.of_isPullback hp inferInstance

theorem isProjectiveMorphism_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    (h : IsProjectiveMorphism fb) : IsProjectiveMorphism fb'' := by
  have hs := h.baseChange (Spec.map (CommRingCat.ofHom (algebraMap L L'')))
  obtain ⟨n, i, hi, hf⟩ := hs
  refine ⟨n, hp.isoPullback.hom ≫ i, inferInstance, ?_⟩
  rw [Category.assoc]
  exact (congrArg (hp.isoPullback.hom ≫ ·) hf).trans (isPullback_iso_pullback hp)

theorem isProjectiveVariety_of_isPullback_baseChange (hp : IsPullback p fb'' fb
    (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    [IsProjectiveVariety L fb] [GeometricallyIrreducible fb] [Smooth fb] [IsCurve L fb] :
    IsProjectiveVariety L'' fb'' := by
  have := isCurve_of_isPullback_baseChange hp
  exact (isProjectiveVariety_iff _ _).2 ⟨inferInstance,
    isProjectiveMorphism_of_isPullback_baseChange hp IsProjectiveVariety.isProjective⟩

end KLOS.MordellWeil.Jacobian.PicDescent

end
