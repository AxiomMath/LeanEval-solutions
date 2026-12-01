module

public import StacksFrontier.RingTheory.GeometricallyIntegral.TFAE
public import StacksFrontier.RingTheory.GeometricallyIntegral.TensorProduct

set_option maxSynthPendingDepth 3

/-!
# Tensor products of fields over an algebraically closed field

EXTERNAL input for `preimage_irreducible` / `van_baseChange`: over an algebraically closed field
`Ω`, `E ⊗_Ω F` is a domain for any two field extensions `E, F` of `Ω`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

/-- **(EXTERNAL.)** If `Ω` is algebraically closed and `E`, `F` are field extensions of `Ω`, then
`E ⊗_Ω F` is an integral domain.  (Stacks Tag 037K/037Q/04KQ/05DY: `Ω` algebraically closed ⇒
`E` is geometrically irreducible over `Ω` — a separably closed field is geometrically irreducible
over itself, a purely transcendental extension plus finite separable extension argument; `Ω`
perfect ⇒ `E` is geometrically reduced.  Hence `E ⊗_Ω F` is irreducible and reduced.) -/
theorem isDomain_tensor_fields (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (E : Type u) [Field E]
    [Algebra Ω E] (F : Type u) [Field F] [Algebra Ω F] : IsDomain (E ⊗[Ω] F) := by
  have : Algebra.IsGeometricallyIntegral Ω F := by
    let e : Ω ≃ₐ[Ω] AlgebraicClosure Ω :=
      AlgEquiv.ofBijective (Algebra.ofId Ω (AlgebraicClosure Ω))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    let φ : F ⊗[Ω] AlgebraicClosure Ω ≃ₐ[Ω] F :=
      (Algebra.TensorProduct.congr AlgEquiv.refl e.symm).trans
        (Algebra.TensorProduct.rid Ω Ω F)
    have : IsDomain (F ⊗[Ω] AlgebraicClosure Ω) :=
      Function.Injective.isDomain φ.toRingHom φ.injective
    exact ((Algebra.isGeometricallyIntegral_tfae Ω F).out 4 1).mp this
  exact Algebra.IsGeometricallyIntegral.isDomain_tensorProduct Ω _ _

/-- `B ⊗ F` is a domain for a domain `B` over algebraically closed `Ω` and a field `F`. -/
theorem isDomain_tensor_of_isDomain (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (B : Type u)
    [CommRing B] [IsDomain B] [Algebra Ω B] (F : Type u) [Field F] [Algebra Ω F] :
    IsDomain (B ⊗[Ω] F) := by
  classical
  haveI := isDomain_tensor_fields Ω (FractionRing B) F
  have hinj : Function.Injective (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom Ω B (FractionRing B)) (AlgHom.id Ω F)) := by
    have : Function.Injective (IsScalarTower.toAlgHom Ω B (FractionRing B)) :=
      IsFractionRing.injective B (FractionRing B)
    exact Module.Flat.rTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom Ω B (FractionRing B)).toLinearMap this
  exact Function.Injective.isDomain _ hinj

end KLOS.Chow.N1.Calc.BaseChange

end
