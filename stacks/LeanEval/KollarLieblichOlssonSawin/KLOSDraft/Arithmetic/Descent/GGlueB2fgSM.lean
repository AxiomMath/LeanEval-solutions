module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs

set_option maxSynthPendingDepth 3

/-!
# G3-B2fg, leaf SM (generalised base): the test ring `(k₁ ⊗_k Ab) ⊗_{k₁} Rr` is a smooth domain
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
open KLOS.Neron.Spec (EssFT essFT_comp essFT_of_surjective essFT_algebraMap_fractionRing)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (k₁ : Type u) [Field k₁] [Algebra k k₁]
  (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr]

theorem testRing_isDomain' [IsDomain Rr] [Algebra.IsGeometricallyIntegral k₁ Rr]
    [IsDomain (k₁ ⊗[k] Ab)] : IsDomain (testRing (k := k) (Ab := Ab) k₁ Rr) :=
  Algebra.IsGeometricallyIntegral.isDomain_tensorProduct k₁ _ _

theorem testRing_smooth [Algebra.Smooth k₁ (k₁ ⊗[k] Ab)] [Algebra.Smooth k₁ Rr] :
    Algebra.Smooth k₁ (testRing (k := k) (Ab := Ab) k₁ Rr) := by
  haveI : Algebra.Smooth (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    inferInstance
  exact Algebra.Smooth.comp k₁ (k₁ ⊗[k] Ab) _

theorem essFT_of_algebra {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
    [Algebra.EssFiniteType A L] : EssFT (algebraMap A L) := by
  have : (algebraMap A L).toAlgebra = (inferInstance : Algebra A L) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold EssFT
  rw [this]
  infer_instance

theorem essFT_incA [Algebra.EssFiniteType k k₁] :
    EssFT (incA (k := k) (Ab := Ab) k₁) := by
  have h1 : EssFT (algebraMap Ab (Ab ⊗[k] k₁)) := by
    haveI := (Algebra.EssFiniteType.baseChange (R := k) (S := k₁) (T := Ab))
    exact essFT_of_algebra
  have h2 : Function.Surjective (Algebra.TensorProduct.comm k Ab k₁).toRingEquiv.toRingHom :=
    (Algebra.TensorProduct.comm k Ab k₁).surjective
  have := essFT_comp _ _ h1 (essFT_of_surjective _ h2)
  convert this using 1
  ext x
  simp [incA]

theorem testRing_essFT' [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr]
    [IsDomain (testRing (k := k) (Ab := Ab) k₁ Rr)] :
    EssFT ((algebraMap (testRing (k := k) (Ab := Ab) k₁ Rr)
        (FractionRing (testRing (k := k) (Ab := Ab) k₁ Rr))).comp
      (psiS (k := k) (Ab := Ab) k₁ Rr)) := by
  haveI : Algebra.FiniteType k₁ Rr := inferInstance
  haveI : Algebra.FiniteType (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    inferInstance
  have h1 : EssFT (algebraMap (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr)) :=
    essFT_of_algebra
  exact essFT_comp _ _ (essFT_comp _ _ (essFT_incA (Ab := Ab) k₁) h1)
    (essFT_algebraMap_fractionRing _)

/-- **`testRing` is formally smooth over `Ab`** (`k₁/k` formally smooth in char `0`, base change). -/
theorem testRing_formallySmooth [CharZero k] [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr] :
    @Algebra.FormallySmooth Ab (testRing (k := k) (Ab := Ab) k₁ Rr) _ _
        (psiS (k := k) (Ab := Ab) k₁ Rr).toAlgebra := by
  letI : Algebra Ab (k₁ ⊗[k] Ab) := (incA (k := k) (Ab := Ab) k₁).toAlgebra
  haveI : Algebra.FormallySmooth k k₁ := Algebra.FormallySmooth.of_perfectField
  have h1 : Algebra.FormallySmooth Ab (k₁ ⊗[k] Ab) := by
    haveI : Algebra.FormallySmooth Ab (Ab ⊗[k] k₁) :=
      inferInstance
    exact Algebra.FormallySmooth.of_equiv
      ({ (Algebra.TensorProduct.comm k Ab k₁) with
        commutes' := fun r => by
          simp [incA, Algebra.TensorProduct.algebraMap_apply]; rfl } :
        Ab ⊗[k] k₁ ≃ₐ[Ab] k₁ ⊗[k] Ab)
  haveI : Algebra.FormallySmooth (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    inferInstance
  haveI : IsScalarTower Ab (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := Algebra.FormallySmooth.comp Ab (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr)
  convert this using 2
  exact Algebra.algebra_ext _ _ (fun r => rfl)

/-- **`testRing` is essentially smooth over `Ab`**: `psiS` is essentially of finite type and
formally smooth. -/
theorem testRing_essSmooth [CharZero k] [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr] :
    EssFT (psiS (k := k) (Ab := Ab) k₁ Rr) ∧
      @Algebra.FormallySmooth Ab (testRing (k := k) (Ab := Ab) k₁ Rr) _ _
        (psiS (k := k) (Ab := Ab) k₁ Rr).toAlgebra := by
  refine ⟨?_, testRing_formallySmooth (Ab := Ab) k₁ Rr⟩
  haveI : Algebra.FiniteType k₁ Rr := inferInstance
  haveI : Algebra.FiniteType (k₁ ⊗[k] Ab) (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    inferInstance
  exact essFT_comp _ _ (essFT_incA (Ab := Ab) k₁) essFT_of_algebra

end KLOS.Descent.G

end
