module

public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Injectivity
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.SmashPowerSymmetricPower
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs

set_option maxSynthPendingDepth 3

/-!
# Pullback of Picard classes along a field extension (node R2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Small

/-- The base change `C ×_K Spec L`. -/
abbrev bcCurve {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of K)) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem geometricallyIntegral_of_smooth {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of K)) [Smooth f] [GeometricallyIrreducible f] :
    GeometricallyIntegral f := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro L _ y
  have : IrreducibleSpace (pullback f y : Scheme.{u}) :=
    pullback_of_geometrically
      (GeometricallyIrreducible.geometrically_irreducibleSpace (f := f)) L y
  have : Smooth (pullback.snd f y) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback f y) ‹Smooth f›
  have hc : ConnectedSpace (pullback f y : Scheme.{u}) := IrreducibleSpace.connectedSpace _
  exact @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth L _ _ (pullback.snd f y) this hc

theorem exists_picard_pullback_injective' (K L : Type u) [Field K] [Field L]
    [Algebra K L] (C : Scheme.{u}) (f : C ⟶ Spec (.of K))
    [IsCurve K f] [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    (hdim : topologicalKrullDim C ≤ 1)
    [IsCurve L (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
    [IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
    (hdim' : topologicalKrullDim (bcCurve L f) ≤ 1) :
    ∃ ι : schemePicard C →+
        schemePicard (bcCurve L f),
      Function.Injective ι ∧
        ∀ x, picardDegree L (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L))))
          hdim' (ι x) = picardDegree K f hdim x := by
  have : GeometricallyIntegral f := geometricallyIntegral_of_smooth f
  have hiso := isIso_globalSections_of_geometricallyIntegral K f
  have hpb := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  let e := Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace
  let e' := Stacks.GluePicard.picardModelAddEquiv
    (bcCurve L f).toRingedSpace
  refine ⟨(e'.toAddMonoidHom.comp (Stacks.Picard.schemePullbackClassHom
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))))) ).comp
      e.symm.toAddMonoidHom, ?_, ?_⟩
  · have h1 : CompactSpace C := (quasiCompact_iff_compactSpace f).mp inferInstance
    have h2 : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated f
    have := @Stacks.Picard.injective_schemePullbackClass_of_globalSectionsIso K L _ _
      (algebraMap K L) C f h1 h2 hiso
    intro a b hab
    apply e.symm.injective
    apply this
    exact e'.injective hab
  · intro x
    have h := Stacks.PicardCurve.picardDegree_schemePullbackClass_of_isPullback hpb hdim hdim'
      (e.symm x)
    rw [show Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace (e.symm x) = x from
      e.apply_symm_apply x] at h
    exact h

end KLOS.MordellWeil.Small

end
