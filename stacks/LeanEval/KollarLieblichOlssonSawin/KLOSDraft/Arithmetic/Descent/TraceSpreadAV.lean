module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadAVDiagram
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Schemes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.SmoothFpqcLocalAtTarget

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety (S1): proof of `spread_abelianVariety`

See `blueprint/B-descent-spread-S1.md`.  Route: `L = colim k₁` over the finite subextensions, so
`Spec L = lim Spec k₁` (`TraceSpreadAVDiagram.lean`); `KLOS.E1.exists_grp_model` descends the
finitely presented group scheme `B` to a stage; the abelian variety axioms descend along the
fpqc cover `Spec L → Spec k₁` (properness, smoothness) plus connectedness
(`isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

open KLOS.MordellWeil.Weak.Spreading (specAlg restrictGrpObj restrictGrp)

/-! ### Descent of the abelian-variety axioms along a field extension -/

/-- (L5) If `X` is a group scheme over a field `K`, `K ⊆ L`, and `X_L` is an abelian variety,
so is `X`. -/
theorem isAbelianVariety_of_pullback (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Over (Spec (.of K))) [GrpObj X]
    [AlgebraicGeometry.IsAbelianVariety L (restrictGrpObj L X)] :
    AlgebraicGeometry.IsAbelianVariety K X := by
  have hg : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (specAlg K L) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  set Y := restrictGrpObj L X
  have hsnd : Y.hom = pullback.snd X.hom (specAlg K L) := rfl
  have hY : IsAbelianVariety L Y := ‹_›
  have hpr : IsProper X.hom := by
    haveI := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
    refine MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsProper) hg ?_
    show IsProper Y.hom
    infer_instance
  have hsm : Smooth X.hom := by
    refine MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @Smooth) hg ?_
    show Smooth Y.hom
    exact smooth_of_isAbelianVariety L Y
  haveI : Surjective (pullback.fst X.hom (specAlg K L)) := inferInstance
  haveI : IsIntegral Y.left := inferInstance
  haveI : ConnectedSpace (pullback X.hom (specAlg K L) : Scheme.{u}) :=
    inferInstanceAs (ConnectedSpace Y.left)
  haveI : ConnectedSpace X.left :=
    Function.Surjective.connectedSpace (α := (pullback X.hom (specAlg K L) : Scheme.{u}))
      (pullback.fst X.hom (specAlg K L)).surjective
      (pullback.fst X.hom (specAlg K L)).continuous
  haveI : GeometricallyReduced X.hom := geometricallyReduced_of_smooth X.hom
  exact isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced K X

/-- Being an abelian variety is invariant under isomorphism in `Over (Spec K)`. -/
theorem isAbelianVariety_of_iso_spread {K : Type u} [Field K] {A A' : Over (Spec (.of K))}
    [GrpObj A] [GrpObj A'] (e : A ≅ A') [AlgebraicGeometry.IsAbelianVariety K A'] :
    AlgebraicGeometry.IsAbelianVariety K A := by
  haveI : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have hw : A.hom = e.hom.left ≫ A'.hom := (Over.w e.hom).symm
  haveI : IsProper A.hom := by rw [hw]; infer_instance
  haveI : GeometricallyIntegral A.hom := by
    rw [geometricallyIntegral_iff, hw]
    exact MorphismProperty.RespectsIso.precomp _ _ _ ((geometricallyIntegral_iff _).1 inferInstance)
  haveI : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  haveI : IsIntegral A.left := IsIntegral.of_isIso e.inv.left
  haveI : IsSeparated A.hom := by rw [hw]; infer_instance
  haveI : LocallyOfFiniteType A.hom := by rw [hw]; infer_instance
  haveI : QuasiCompact A.hom := by rw [hw]; infer_instance
  haveI : IsVariety K A.hom := IsVariety.mk
  exact { toIsProperVariety := IsProperVariety.mk, toGeometricallyIntegral := ‹_› }

/-! ### The main statement -/

variable {k₀ : Type u} [Field k₀] (L : Type u) [Field L] [Algebra k₀ L]

/-- **(S1) Spreading out an abelian variety.** An abelian variety over an algebraic extension `L/k₀` is
the base change of an abelian variety over a finite subextension `k₁`, as group objects. -/
theorem spread_abelianVariety [Algebra.IsAlgebraic k₀ L] (B : Over (Spec (CommRingCat.of L)))
    [GrpObj B] [IsCommMonObj B] [AlgebraicGeometry.IsAbelianVariety L B] :
    ∃ (k₁ : IntermediateField k₀ L) (_ : FiniteDimensional k₀ k₁)
      (B₁ : Over (Spec (CommRingCat.of k₁))) (_ : GrpObj B₁) (_ : IsCommMonObj B₁)
      (_ : AlgebraicGeometry.IsAbelianVariety k₁ B₁),
      Nonempty ((Over.pullback (specSub L k₁)).mapGrp.obj (Grp.mk B₁) ≅ Grp.mk B) := by
  haveI : FinitePresentation B.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  letI : GrpObj (show Over (finSubCone k₀ L).pt from B) := ‹GrpObj B›
  obtain ⟨k, X, g, β, hX, r1, r2, r3⟩ :=
    KLOS.E1.exists_grp_model (finSubDiagram k₀ L) (finSubCone k₀ L) (finSubConeIsLimit k₀ L) B
      ‹_›
  let X' : Over (Spec (CommRingCat.of k.1)) := X
  letI : GrpObj X' := g
  letI : GrpObj (restrictGrpObj L X') := restrictGrp L X'
  let β' : restrictGrpObj L X' ≅ B := β
  haveI : IsMonHom β'.hom := ⟨r1, r2⟩
  haveI hav : AlgebraicGeometry.IsAbelianVariety k.1 X' := by
    haveI : AlgebraicGeometry.IsAbelianVariety L (restrictGrpObj L X') :=
      isAbelianVariety_of_iso_spread (A := restrictGrpObj L X') (A' := B) β'
    exact isAbelianVariety_of_pullback k.1 L X'
  haveI : IsCommMonObj X' := isCommMonObj_of_isProper_of_geometricallyIntegral X'
  exact ⟨k.1, k.2, X', inferInstance, inferInstance, hav, ⟨Grp.mkIso' β'⟩⟩

end KLOS.Descent

end
