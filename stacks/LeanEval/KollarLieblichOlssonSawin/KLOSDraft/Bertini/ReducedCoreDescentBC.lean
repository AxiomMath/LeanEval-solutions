module

public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.TensorProduct.Quotient

set_option maxSynthPendingDepth 3

/-!
# Base change of the generic hyperplane ring

For `F`-algebras `L → L'` and `x : ι → L`, the ring `(L ⊗_F R)/(∑ xᵢ ⊗ gᵢ)` base changes along
`L → L'` to `(L' ⊗_F R)/(∑ xᵢ ⊗ gᵢ)`; in particular one is reduced iff the other is.
-/

@[expose] public noncomputable section

namespace KLOS

open scoped TensorProduct

/-- The base change of `(L ⊗_F R)/(∑ xᵢ ⊗ gᵢ)` along `L → L'` is `(L' ⊗_F R)/(∑ xᵢ ⊗ gᵢ)`. -/
def hyperplaneBaseChangeEquiv {F R L L' : Type*} [CommRing F] [CommRing R] [Algebra F R]
    [CommRing L] [Algebra F L] [CommRing L'] [Algebra F L'] [Algebra L L'] [IsScalarTower F L L']
    {ι : Type*} [Fintype ι] (g : ι → R) (x : ι → L) :
    L' ⊗[L] ((L ⊗[F] R) ⧸ Ideal.span {∑ i, x i ⊗ₜ[F] g i}) ≃+*
      (L' ⊗[F] R) ⧸ Ideal.span {∑ i, algebraMap L L' (x i) ⊗ₜ[F] g i} :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := L) L' (L ⊗[F] R) L'
      (Ideal.span {∑ i, x i ⊗ₜ[F] g i})).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _ (Algebra.TensorProduct.cancelBaseChange F L L' L' R).toRingEquiv <| by
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
      congr 2
      simp [TensorProduct.tmul_sum, Algebra.algebraMap_eq_smul_one]

theorem isReduced_hyperplane_baseChange_iff {F R L L' : Type*} [CommRing F] [CommRing R]
    [Algebra F R] [CommRing L] [Algebra F L] [CommRing L'] [Algebra F L'] [Algebra L L']
    [IsScalarTower F L L'] {ι : Type*} [Fintype ι] (g : ι → R) (x : ι → L) :
    IsReduced (L' ⊗[L] ((L ⊗[F] R) ⧸ Ideal.span {∑ i, x i ⊗ₜ[F] g i})) ↔
      IsReduced ((L' ⊗[F] R) ⧸ Ideal.span {∑ i, algebraMap L L' (x i) ⊗ₜ[F] g i}) :=
  ⟨fun _ => isReduced_of_injective _ (hyperplaneBaseChangeEquiv (L' := L') g x).symm.injective,
    fun _ => isReduced_of_injective _ (hyperplaneBaseChangeEquiv (L' := L') g x).injective⟩

end KLOS

end
