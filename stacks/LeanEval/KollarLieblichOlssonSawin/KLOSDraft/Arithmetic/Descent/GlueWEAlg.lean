module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2

set_option maxSynthPendingDepth 3

/-!
# Algebra for the closed case of `relWeil_testRing`

For `K` algebraically closed, `B = K ⊗_k A'`, `S = B ⊗_K Rr`: `S ⊗_B S` is a domain, smooth over `K`.
-/

@[expose] public noncomputable section

open TensorProduct Polynomial

universe u


namespace KLOS.Descent.WE

/-- Over an algebraically closed field, the tensor product of two domains is a domain. -/
theorem isDomain_tensor_domains (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (B E : Type u)
    [CommRing B] [IsDomain B] [Algebra Ω B] [CommRing E] [IsDomain E] [Algebra Ω E] :
    IsDomain (B ⊗[Ω] E) := by
  classical
  haveI : IsDomain (B ⊗[Ω] FractionRing E) :=
    KLOS.Chow.N1.Calc.BaseChange.isDomain_tensor_of_isDomain Ω B (FractionRing E)
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Ω B)
      (IsScalarTower.toAlgHom Ω E (FractionRing E))) := by
    have : Function.Injective (IsScalarTower.toAlgHom Ω E (FractionRing E)) :=
      IsFractionRing.injective E (FractionRing E)
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom Ω E (FractionRing E)).toLinearMap this
  exact Function.Injective.isDomain _ hinj

section

variable {k : Type u} [Field k] {f : k[X]} (K : Type u) [Field K] [Algebra k K]
  (Rr : Type u) [CommRing Rr] [Algebra K Rr]

instance smooth_localizationAway (k : Type u) [Field k] (f : k[X]) :
    Algebra.Smooth k (Localization.Away f) := by
  haveI : Algebra.Smooth k[X] (Localization.Away f) := Algebra.Smooth.of_isLocalization_Away f
  haveI : Algebra.Smooth k k[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k k[X] (Localization.Away f)

/-- `S` is smooth over `B = K ⊗_k A'`. -/
theorem smooth_testRing_base [Algebra.Smooth K Rr] :
    Algebra.Smooth (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr) := inferInstance

/-- `S` is smooth over `K`. -/
theorem smooth_testRing [Algebra.Smooth K Rr] :
    Algebra.Smooth K (testRing (f := f) K Rr) := by
  haveI : Algebra.Smooth K (K ⊗[k] Localization.Away f) := inferInstance
  haveI := smooth_testRing_base (f := f) K Rr
  exact Algebra.Smooth.comp K (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)

/-- `B` is a domain if `S` is. -/
theorem isDomain_base [IsDomain Rr] [IsDomain (testRing (f := f) K Rr)] :
    IsDomain (K ⊗[k] Localization.Away f) :=
  Function.Injective.isDomain
    (Algebra.TensorProduct.includeLeft : (K ⊗[k] Localization.Away f) →ₐ[K]
      (K ⊗[k] Localization.Away f) ⊗[K] Rr).toRingHom
    (Algebra.TensorProduct.includeLeft_injective (R := K) (S := K) (RingHom.injective _))

/-- `S ⊗_B S` is a domain (for `K` algebraically closed). -/
theorem isDomain_testRing_sq [IsAlgClosed K] [IsDomain Rr] [IsDomain (testRing (f := f) K Rr)] :
    IsDomain (testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr) := by
  haveI := isDomain_tensor_domains K (testRing (f := f) K Rr) Rr
  let e : testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr ≃ₐ[testRing (f := f) K Rr]
      testRing (f := f) K Rr ⊗[K] Rr :=
    Algebra.TensorProduct.cancelBaseChange K (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)
      (testRing (f := f) K Rr) Rr
  exact e.toRingEquiv.toMulEquiv.isDomain

/-- `S ⊗_B S` is smooth over `K`. -/
theorem smooth_testRing_sq [Algebra.Smooth K Rr] :
    Algebra.Smooth K (testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr) := by
  haveI := smooth_testRing (f := f) K Rr
  haveI := smooth_testRing_base (f := f) K Rr
  haveI : Algebra.Smooth (testRing (f := f) K Rr)
    (testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr) := inferInstance
  haveI : IsScalarTower K (testRing (f := f) K Rr)
      (testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := testRing (f := f) K Rr)
      (A := testRing (f := f) K Rr ⊗[K ⊗[k] Localization.Away f] testRing (f := f) K Rr)
      fun _ => rfl
  exact Algebra.Smooth.comp K (testRing (f := f) K Rr) _

end

end KLOS.Descent.WE

end
