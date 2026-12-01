module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import StacksFrontier.AlgebraicGeometry.Examples.CoefficientProjFibreModels

set_option maxSynthPendingDepth 3

/-!
# Comparison of the LeanEval notion of projective morphism with Stacks' H-projective morphisms
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs
  Stacks.ProjectiveCohomology

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projToSpec_eq_projModelToSpec (R : Type u) [CommRing R] (m : ℕ) :
    projToSpec (polyGrading R m) = projModelToSpec R m := by
  rw [projModelToSpec_eq, Stacks.CoefficientProj.polyDegreeZeroHom_eq]
  rfl

theorem isProjectiveHom_of_isProjectiveMorphism {X : Scheme.{u}} {R : Type u}
    [CommRing R] {f : X ⟶ Spec (.of R)} (h : IsProjectiveMorphism f) :
    IsProjectiveHom f := by
  obtain ⟨m, i, hi, hf⟩ := h
  refine ⟨m + 1, i ≫ (projModelIso R m).inv, ?_, ?_⟩
  · haveI := hi
    infer_instance
  · have key := projModelIso_hom_structureMorphism R m
    rw [← projToSpec_eq_projModelToSpec] at key
    rw [← key, ← hf]
    simp
    rfl

end KLOS

end
