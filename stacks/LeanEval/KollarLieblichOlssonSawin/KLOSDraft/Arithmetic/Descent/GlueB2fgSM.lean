module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs

set_option maxSynthPendingDepth 3

/-!
# G3-B2fg, leaf SM: the test ring `(k₁ ⊗_k A') ⊗_{k₁} Rr` is a smooth domain
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (f : k[X]) (k₁ : Type u) [Field k₁] [Algebra k k₁]

/-- `k₁ ⊗_k k[X]_f ≃ₐ[k₁] k₁[X]_f`. -/
def barEquiv : k₁ ⊗[k] Localization.Away f ≃ₐ[k₁] A1 f k₁ :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (σ1 f k₁) (ρ1 f k₁) (σ1_ρ1 f k₁) (ρ1_σ1 f k₁)) (fun r => by
    show σ1 f k₁ (algebraMap k₁ _ r) = _
    simp [σ1, ιkAlg, ιk]
    exact (IsScalarTower.algebraMap_apply k₁ k₁[X] (A1 f k₁) r).symm)

theorem A1_isDomain (hf : f ≠ 0) : IsDomain (A1 f k₁) :=
  KLOS.Neron.Spec.isDomain_away (f := f.map (algebraMap k k₁))
    (fun h => hf ((Polynomial.map_eq_zero_iff (algebraMap k k₁).injective).1 h))

instance A1_smooth : Algebra.Smooth k₁ (A1 f k₁) := by
  unfold A1
  haveI : Algebra.Smooth k₁[X] (Localization.Away (f.map (algebraMap k k₁))) :=
    Algebra.Smooth.of_isLocalization_Away (f.map (algebraMap k k₁))
  haveI : Algebra.Smooth k₁ k₁[X] := by
    haveI : Algebra.FormallySmooth k₁ k₁[X] := inferInstance
    haveI : Algebra.FinitePresentation k₁ k₁[X] := inferInstance
    exact ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k₁ k₁[X] _

theorem bar_isDomain (hf : f ≠ 0) : IsDomain (k₁ ⊗[k] Localization.Away f) := by
  haveI := A1_isDomain f k₁ hf
  exact (barEquiv f k₁).toRingEquiv.toMulEquiv.isDomain_iff.2 inferInstance

theorem bar_smooth : Algebra.Smooth k₁ (k₁ ⊗[k] Localization.Away f) :=
  Algebra.Smooth.of_equiv (barEquiv f k₁).symm

variable (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr]

theorem testRing_isDomain' [IsDomain Rr] [Algebra.IsGeometricallyIntegral k₁ Rr] (hf : f ≠ 0) :
    IsDomain (testRing (f := f) k₁ Rr) := by
  haveI := bar_isDomain f k₁ hf
  exact Algebra.IsGeometricallyIntegral.isDomain_tensorProduct k₁ _ _

theorem testRing_smooth [Algebra.Smooth k₁ Rr] :
    Algebra.Smooth k₁ (testRing (f := f) k₁ Rr) := by
  haveI := bar_smooth f k₁
  haveI : Algebra.Smooth (k₁ ⊗[k] Localization.Away f) (testRing (f := f) k₁ Rr) :=
    inferInstance
  exact Algebra.Smooth.comp k₁ (k₁ ⊗[k] Localization.Away f) _

open KLOS.Neron.Spec in
theorem essFT_of_algebra {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
    [Algebra.EssFiniteType A L] : EssFT (algebraMap A L) := by
  have : (algebraMap A L).toAlgebra = (inferInstance : Algebra A L) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold EssFT
  rw [this]
  infer_instance

open KLOS.Neron.Spec in
theorem essFT_incA [Algebra.EssFiniteType k k₁] :
    EssFT (incA (f := f) k₁) := by
  have h1 : EssFT (algebraMap (Localization.Away f) (Localization.Away f ⊗[k] k₁)) := by
    haveI := (Algebra.EssFiniteType.baseChange (R := k) (S := k₁) (T := Localization.Away f))
    exact essFT_of_algebra
  have h2 : Function.Surjective (Algebra.TensorProduct.comm k (Localization.Away f) k₁).toRingEquiv.toRingHom :=
    (Algebra.TensorProduct.comm k (Localization.Away f) k₁).surjective
  have := essFT_comp _ _ h1 (essFT_of_surjective _ h2)
  convert this using 1
  ext x
  simp [incA]

open KLOS.Neron.Spec in
theorem testRing_essFT' [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr]
    [IsDomain (testRing (f := f) k₁ Rr)] :
    EssFT ((algebraMap (testRing (f := f) k₁ Rr)
        (FractionRing (testRing (f := f) k₁ Rr))).comp (psiS (f := f) k₁ Rr)) := by
  haveI : Algebra.FiniteType k₁ Rr := inferInstance
  haveI : Algebra.FiniteType (k₁ ⊗[k] Localization.Away f) (testRing (f := f) k₁ Rr) :=
    inferInstance
  have h1 : EssFT (algebraMap (k₁ ⊗[k] Localization.Away f) (testRing (f := f) k₁ Rr)) :=
    essFT_of_algebra
  exact essFT_comp _ _ (essFT_comp _ _ (essFT_incA f k₁) h1) (essFT_algebraMap_fractionRing _)

open KLOS.Neron.Spec in
/-- **`testRing` is essentially smooth over `A'`** (needed by W-pic's final `aj_fam`): the structure map
`psiS : A' → S` makes `S` formally smooth and essentially of finite type over `A' = k[X]_f`.
Proof: `k₁/k` is formally smooth (char `0`, perfect), hence so is `A' → k₁ ⊗_k A'` (base change), and
`k₁ ⊗_k A' → S` is the base change of the smooth `k₁ → Rr`. -/
theorem testRing_formallySmooth [CharZero k] [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr] :
    @Algebra.FormallySmooth (Localization.Away f) (testRing (f := f) k₁ Rr) _ _
        (psiS (f := f) k₁ Rr).toAlgebra := by
  letI : Algebra (Localization.Away f) (k₁ ⊗[k] Localization.Away f) := (incA (f := f) k₁).toAlgebra
  haveI : Algebra.FormallySmooth k k₁ := Algebra.FormallySmooth.of_perfectField
  have h1 : Algebra.FormallySmooth (Localization.Away f) (k₁ ⊗[k] Localization.Away f) := by
    haveI : Algebra.FormallySmooth (Localization.Away f) (Localization.Away f ⊗[k] k₁) :=
      inferInstance
    exact Algebra.FormallySmooth.of_equiv
      ({ (Algebra.TensorProduct.comm k (Localization.Away f) k₁) with
        commutes' := fun r => by
          simp [incA, Algebra.TensorProduct.algebraMap_apply]; rfl } :
        Localization.Away f ⊗[k] k₁ ≃ₐ[Localization.Away f] k₁ ⊗[k] Localization.Away f)
  haveI : Algebra.FormallySmooth (k₁ ⊗[k] Localization.Away f) (testRing (f := f) k₁ Rr) :=
    inferInstance
  haveI : IsScalarTower (Localization.Away f) (k₁ ⊗[k] Localization.Away f)
      (testRing (f := f) k₁ Rr) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := Algebra.FormallySmooth.comp (Localization.Away f) (k₁ ⊗[k] Localization.Away f)
    (testRing (f := f) k₁ Rr)
  convert this using 2
  exact Algebra.algebra_ext _ _ (fun r => rfl)

open KLOS.Neron.Spec in
/-- **`testRing` is essentially smooth over `A'`**: `psiS` is essentially of finite type and
formally smooth.  (Needs `IsDomain` only for the fraction-field step of `EssFT` of `S`; here
`EssFT psiS` is from `essFT_incA` and the finite type of `Rr`.) -/
theorem testRing_essSmooth [CharZero k] [Algebra.EssFiniteType k k₁] [Algebra.Smooth k₁ Rr] :
    EssFT (psiS (f := f) k₁ Rr) ∧
      @Algebra.FormallySmooth (Localization.Away f) (testRing (f := f) k₁ Rr) _ _
        (psiS (f := f) k₁ Rr).toAlgebra := by
  refine ⟨?_, testRing_formallySmooth f k₁ Rr⟩
  haveI : Algebra.FiniteType k₁ Rr := inferInstance
  haveI : Algebra.FiniteType (k₁ ⊗[k] Localization.Away f) (testRing (f := f) k₁ Rr) :=
    inferInstance
  exact essFT_comp _ _ (essFT_incA f k₁) essFT_of_algebra

end KLOS.Descent

end
