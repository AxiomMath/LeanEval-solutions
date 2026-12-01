module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurve
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardFunctorRepresentable

set_option maxSynthPendingDepth 3

/-!
# Existence of the Jacobian `(J, e : yonedaGrp J ≅ Pic⁰_{X/k,σ})` over an algebraically closed field

Unconditional form (for an arbitrary rational point `σ`) of the private
`Stacks.RigidifiedPicard.exists_smooth_grp_iso_functorZero_of_claim` (`PicardOfCurve.lean`), with the
inputs discharged exactly as in `isRepresentable_picardFunctor_of_isSepClosed`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.RigidifiedPicard

universe u

namespace KLOS.AV

private def hilbertRep {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (hproj : IsProjectiveMorphism f) (d : ℕ) : Σ H : Over (Spec (.of k)),
      Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H d :=
  (Stacks.Hilbert.exists_representsHilbertFunctorOfRank_of_isProjectiveMorphism
    (Over.mk f) hproj d).some

/-- **The Jacobian of a pointed smooth projective curve over an algebraically closed field**:
`Pic⁰_{X/k,σ}` is represented by a smooth group scheme. -/
theorem exists_smooth_grp_iso_functorZero_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [Smooth f]
    (hproj : IsProjectiveMorphism f) (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    haveI : IsProper f := isProper_of_isProjectiveMorphism f hproj
    haveI : GeometricallyIrreducible f := geometricallyIrreducible_of_isCurve_of_isSepClosed k f
    haveI : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
    ∃ A : Grp (Over (Spec (.of k))), Nonempty (yonedaGrp.obj A ≅
      functorZero f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ) ∧ Smooth A.X.hom := by
  have : IsProper f := isProper_of_isProjectiveMorphism f hproj
  have : GeometricallyIrreducible f := geometricallyIrreducible_of_isCurve_of_isSepClosed k f
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
  have hdimX : topologicalKrullDim X ≤ 1 :=
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  have HH := hilbertRep f hproj
  have h0 := Stacks.WeilCohomology.curveHasOneDimensionalSections k f
  have := GenusOne.isEffectiveCartierDivisor f h0 σ hσ
  set θ : Stacks.Picard.ofScheme X := genus f • Stacks.Divisors.picardClass
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨{GenusOne.point σ}, GenusOne.isClosed_point f σ hσ⟩ : TopologicalSpace.Closeds X))
  have hθ : invertibleCurveDegreeHom k f hdimX θ = genus f := by
    rw [map_nsmul, invertibleCurveDegreeHom_divisorPicardClass_point k f hdimX h0 σ hσ,
      nsmul_eq_mul, mul_one]
  have h0B9Y : Stacks.WeilCohomology.PrescribedCohomologyTranslate k :=
    Stacks.WeilCohomology.prescribedCohomologyTranslate_of_isSepClosed k
  exact exists_smooth_grp_iso_functorZero f hdimX _ σ hσ θ hθ
    (fun d => (HH d).1) (fun d => (HH d).2)
    (fun T c => Stacks.WeilCohomology.cohomologyLocusDivisorExistence k f T c)
    (fun T Z Z' => Stacks.WeilCohomology.cohomologyLocusDivisorUniqueness k f T Z Z')
    (fun L _ _ c hc => h0B9Y f L c _ hc θ hθ)

end KLOS.AV

end
