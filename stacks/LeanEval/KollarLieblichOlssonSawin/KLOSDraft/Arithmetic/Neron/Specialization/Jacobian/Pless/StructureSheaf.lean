module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSchemeCurve.PointedCurveStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Descent.FaithfullyFlatPushforwardUnit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.SplittingField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Plumbing

set_option maxSynthPendingDepth 3

/-!
# `𝒪_T ≅ f_{T*}𝒪_{X_T}` for a smooth projective geometrically connected curve without a point

Stacks 0B9U needs a rational point only to see `Γ(X,𝒪) = k`; this is a statement about `f`,
descended from a finite extension over which a point exists (`isIso_unitToPushforwardUnit_of_isPullback`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.Pless

theorem isIso_c_pullback_snd_of_isCurve {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsCurve K f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety K f]
    {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of K)) :
    IsIso (pullback.snd f g).toLRSHom.toHom.c := by
  classical
  haveI : Nonempty X := inferInstance
  obtain ⟨x, φ, -, hx⟩ := KLOS.Neron.Spec.SplittingField.exists_finite_point f
  letI : Algebra K (X.residueField x) := φ.toAlgebra
  let g₀ : Spec (CommRingCat.of (X.residueField x)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom φ)
  have H : IsPullback (pullback.fst f g₀) (pullback.snd f g₀) f g₀ :=
    IsPullback.of_hasPullback f g₀
  haveI : IsCurve (X.residueField x) (pullback.snd f g₀) :=
    KLOS.MordellWeil.Jacobian.PicDescent.isCurve_of_isPullback_baseChange H
  haveI : IsProper (pullback.snd f g₀) :=
    KLOS.MordellWeil.Jacobian.PicDescent.isProper_of_isPullback_baseChange H
  let σ'' : Spec (CommRingCat.of (X.residueField x)) ⟶ pullback f g₀ :=
    pullback.lift (X.fromSpecResidueField x) (𝟙 _) hx
  have hσ'' : σ'' ≫ pullback.snd f g₀ = 𝟙 _ := pullback.lift_snd _ _ _
  have h'' : IsIso (Scheme.Modules.unitToPushforwardUnit (pullback.snd f g₀)) :=
    (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit
      (pullback.snd f g₀)).1 (isIso_c_of_section_of_universallyClosed _ σ'' hσ'')
  haveI : Flat g₀ := inferInstance
  have hsurj : Function.Surjective g₀.base := by
    have : Surjective g₀ := inferInstance
    exact this.surj
  have hf0 : IsIso (Scheme.Modules.unitToPushforwardUnit f) :=
    Scheme.Modules.isIso_unitToPushforwardUnit_of_isPullback H hsurj h''
  exact (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit
    _).2 (Stacks.AlgebraicGeometry.AffinePushforward.isIso_unitToPushforwardUnit_of_isPullback
      (IsPullback.of_hasPullback f g) hf0)

end KLOS.Neron.Spec.Pless

end
