module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda

set_option maxSynthPendingDepth 3

/-!
# Evaluation of a scheme-level morphism `B × Spec Ā ⟶ J` on points: `evalAt` versus `pullLift`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

theorem evalAt_eq_pullLift {kbar : Type u} [Field kbar] [Algebra k kbar]
    (A : Type u) [CommRing A] [Algebra k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : Bbc k kbar A B ⟶ Jbc k kbar A J)
    {R : Type u} [CommRing R] (χ : kbar ⊗[k] A →+* R) (x : PtsAt B (χ.comp (algebraMap kbar (kbar ⊗[k] A)))) :
    letI : Algebra kbar R := (χ.comp (algebraMap kbar (kbar ⊗[k] A))).toAlgebra
    letI : Algebra (kbar ⊗[k] A) R := χ.toAlgebra
    haveI : IsScalarTower kbar (kbar ⊗[k] A) R := IsScalarTower.of_algebraMap_eq (fun c => rfl)
    evalAt τ (x : constPts B R) = pullLift (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar) (B := A)) B χ rfl x ≫ τ := by
  unfold evalAt
  congr 1
  apply Over.OverMorphism.ext
  simp [liftPt, pullLift, Over.mapPullbackAdj, prHom]
  congr 1

end KLOS.Descent

end
