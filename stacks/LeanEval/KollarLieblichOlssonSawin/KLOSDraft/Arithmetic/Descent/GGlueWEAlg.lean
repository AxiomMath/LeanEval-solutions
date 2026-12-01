module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2

set_option maxSynthPendingDepth 3

/-!
# Algebra for the closed case of `relWeil_testRing`

For `K` algebraically closed, `B = K ⊗_k A'`, `S = B ⊗_K Rr`: `S ⊗_B S` is a domain, smooth over `K`.
-/

@[expose] public noncomputable section

open TensorProduct Polynomial

universe u

namespace KLOS.Descent.G.WE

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

open KLOS.Neron.Spec.G (IsGBase)
open KLOS.Descent.G (testRing psiS)

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]

/-- `S` is smooth over `B = K ⊗_k Ab`. -/
theorem smooth_testRing_base [Algebra.Smooth K Rr] :
    Algebra.Smooth (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) := inferInstance

/-- `S` is smooth over `K` (given that `B = K ⊗_k Ab` is). -/
theorem smooth_testRing [Algebra.Smooth K Rr] [Algebra.Smooth K (K ⊗[k] Ab)] :
    Algebra.Smooth K (testRing (k := k) (Ab := Ab) K Rr) := by
  haveI := smooth_testRing_base (k := k) (Ab := Ab) K Rr
  exact Algebra.Smooth.comp K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)

/-- `B` is a domain if `S` is. -/
theorem isDomain_base [IsDomain Rr] [IsDomain (testRing (k := k) (Ab := Ab) K Rr)] :
    IsDomain (K ⊗[k] Ab) :=
  Function.Injective.isDomain
    (Algebra.TensorProduct.includeLeft : (K ⊗[k] Ab) →ₐ[K]
      (K ⊗[k] Ab) ⊗[K] Rr).toRingHom
    (Algebra.TensorProduct.includeLeft_injective (R := K) (S := K) (RingHom.injective _))

/-- `S ⊗_B S` is a domain (for `K` algebraically closed). -/
theorem isDomain_testRing_sq [IsAlgClosed K] [IsDomain Rr]
    [IsDomain (testRing (k := k) (Ab := Ab) K Rr)] :
    IsDomain (testRing (k := k) (Ab := Ab) K Rr ⊗[K ⊗[k] Ab] testRing (k := k) (Ab := Ab) K Rr) := by
  haveI := isDomain_tensor_domains K (testRing (k := k) (Ab := Ab) K Rr) Rr
  let e : testRing (k := k) (Ab := Ab) K Rr ⊗[K ⊗[k] Ab] testRing (k := k) (Ab := Ab) K Rr
      ≃ₐ[testRing (k := k) (Ab := Ab) K Rr] testRing (k := k) (Ab := Ab) K Rr ⊗[K] Rr :=
    Algebra.TensorProduct.cancelBaseChange K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
      (testRing (k := k) (Ab := Ab) K Rr) Rr
  exact e.toRingEquiv.toMulEquiv.isDomain

/-- `S ⊗_B S` is smooth over `K`. -/
theorem smooth_testRing_sq [Algebra.Smooth K Rr] [Algebra.Smooth K (K ⊗[k] Ab)] :
    Algebra.Smooth K (testRing (k := k) (Ab := Ab) K Rr ⊗[K ⊗[k] Ab] testRing (k := k) (Ab := Ab) K Rr) := by
  haveI := smooth_testRing (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing_base (k := k) (Ab := Ab) K Rr
  haveI : Algebra.Smooth (testRing (k := k) (Ab := Ab) K Rr)
    (testRing (k := k) (Ab := Ab) K Rr ⊗[K ⊗[k] Ab] testRing (k := k) (Ab := Ab) K Rr) := inferInstance
  exact Algebra.Smooth.comp K (testRing (k := k) (Ab := Ab) K Rr) _

end

end KLOS.Descent.G.WE

end
