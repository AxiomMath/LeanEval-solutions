module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCore

set_option maxSynthPendingDepth 3

/-!
# Descent of the generic hyperplane section to a non-closed base field

`KLOS.generic_hyperplane_isReduced` is stated over an algebraically closed field `F`.  Here we
deduce the same statement over an arbitrary field `k`, for `R` geometrically reduced: for `K ⊇ k`
and `x : ι → K` algebraically independent over `k`, embed `K` into `K̄ := AlgebraicClosure K`, let
`F` be the algebraic closure of `k` in `K̄` and apply the black box to `F ⊗[k] R` (reduced since
`R` is geometrically reduced and `F/k` is algebraic).
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `ChartUnramified` is stable under base change `k → F`. -/
theorem chartUnramified_baseChange {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {ι : Type} [DecidableEq ι] (g : ι → R) (j : ι) (hj : IsUnit (g j))
    (hu : ChartUnramified k g j hj) (F : Type u) [Field F] [Algebra k F] :
    ChartUnramified F (fun i => (1 : F) ⊗ₜ[k] g i) j
      (hj.map (Algebra.TensorProduct.includeRight : R →ₐ[k] F ⊗[k] R)) := by
  set hj' := hj.map (Algebra.TensorProduct.includeRight : R →ₐ[k] F ⊗[k] R)
  letI : Algebra (MvPolynomial {i // i ≠ j} k) R := (chartMap k g j hj).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial {i // i ≠ j} F) (F ⊗[k] R) :=
    (chartMap F (fun i => (1 : F) ⊗ₜ[k] g i) j hj').toRingHom.toAlgebra
  letI : Algebra R (F ⊗[k] R) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial {i // i ≠ j} k) (F ⊗[k] R) :=
    ((algebraMap R (F ⊗[k] R)).comp (algebraMap (MvPolynomial {i // i ≠ j} k) R)).toAlgebra
  have hinv : ((hj'.unit⁻¹ : (F ⊗[k] R)ˣ) : F ⊗[k] R) = 1 ⊗ₜ[k] ((hj.unit⁻¹ : Rˣ) : R) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    show (1 : F) ⊗ₜ[k] g j * _ = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsUnit.mul_val_inv,
      Algebra.TensorProduct.one_def]
  have h1 : IsScalarTower k R (F ⊗[k] R) := .of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have h2 : IsScalarTower (MvPolynomial {i // i ≠ j} k) R (F ⊗[k] R) :=
    .of_algebraMap_eq fun _ => rfl
  have h3 : IsScalarTower (MvPolynomial {i // i ≠ j} k) (MvPolynomial {i // i ≠ j} F)
      (F ⊗[k] R) := .of_algebraMap_eq fun p => by
    change (Algebra.TensorProduct.includeRight : R →ₐ[k] F ⊗[k] R) (chartMap k g j hj p) =
      chartMap F (fun i => (1 : F) ⊗ₜ[k] g i) j hj' (MvPolynomial.map (algebraMap k F) p)
    induction p using MvPolynomial.induction_on with
    | C a => simp [Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.map_X]
      simp only [chartMap, MvPolynomial.aeval_X, Algebra.TensorProduct.includeRight_apply]
      congr 1
      erw [hinv]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have h4 : IsScalarTower k (MvPolynomial {i // i ≠ j} F) (F ⊗[k] R) := .of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
  have h5 : IsScalarTower F (MvPolynomial {i // i ≠ j} F) (F ⊗[k] R) := .of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
  have hpush : Algebra.IsPushout (MvPolynomial {i // i ≠ j} k) R (MvPolynomial {i // i ≠ j} F)
      (F ⊗[k] R) :=
    (Algebra.IsPushout.comp_iff k (MvPolynomial {i // i ≠ j} k) F
      (MvPolynomial {i // i ≠ j} F)).mp inferInstance
  have hu' : (algebraMap (MvPolynomial {i // i ≠ j} k) R).FormallyUnramified := hu
  exact RingHom.FormallyUnramified.isStableUnderBaseChange _ _ _ _ hu'

/-- The black box `KLOS.generic_hyperplane_isReduced` applied to `F ⊗[k] R` for an algebraically
closed algebraic extension `F` of `k`, transported to `(L ⊗[k] R)/(∑ yᵢ ⊗ gᵢ)`. -/
theorem generic_hyperplane_isReduced_of_algClosed_tower
    {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra.IsGeometricallyReduced k R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified k g j hj)
    {F L : Type u} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] [IsAlgClosed F] [Algebra.IsAlgebraic k F]
    (y : ι → L) (hy : AlgebraicIndependent F y) :
    IsReduced ((L ⊗[k] R) ⧸ Ideal.span {∑ i, y i ⊗ₜ[k] g i}) := by
  have hred := generic_hyperplane_isReduced (F := F) (R := F ⊗[k] R)
    (fun i => (1 : F) ⊗ₜ[k] g i) j _ (chartUnramified_baseChange g j hj hu F) y hy
  let e := (Algebra.TensorProduct.cancelBaseChange k F L L R).toRingEquiv
  refine isReduced_of_injective (Ideal.quotientEquiv (Ideal.span {∑ i, y i ⊗ₜ[k] g i})
    (Ideal.span {∑ i, y i ⊗ₜ[F] ((1 : F) ⊗ₜ[k] g i)}) e.symm ?_).toRingHom
    (RingEquiv.injective _)
  rw [Ideal.map_span, Set.image_singleton, map_sum]
  congr 3

/-- **The generic hyperplane section over an arbitrary field.**  For `R` geometrically reduced of
finite type over a field `k` with `ChartUnramified k g j hj`, a field `K ⊇ k` and `x : ι → K`
algebraically independent over `k`, the ring `(K ⊗[k] R)/(∑ xᵢ ⊗ gᵢ)` is reduced. -/
theorem generic_hyperplane_isReduced_of_isGeometricallyReduced
    {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra.IsGeometricallyReduced k R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified k g j hj)
    {K : Type u} [Field K] [Algebra k K] (x : ι → K) (hx : AlgebraicIndependent k x) :
    IsReduced ((K ⊗[k] R) ⧸ Ideal.span {∑ i, x i ⊗ₜ[k] g i}) := by
  let L := AlgebraicClosure K
  let F := algebraicClosure k L
  haveI : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  set y : ι → L := fun i => algebraMap K L (x i)
  have hy : AlgebraicIndependent F y :=
    (hx.map' (f := IsScalarTower.toAlgHom k K L) (algebraMap K L).injective).extendScalars F
  have hredL := generic_hyperplane_isReduced_of_algClosed_tower g j hj hu (F := F) y hy
  -- descend along `K → L`
  let M := (K ⊗[k] R) ⧸ Ideal.span {∑ i, x i ⊗ₜ[k] g i}
  have hLM : IsReduced (L ⊗[K] M) := by
    have ht : Algebra.TensorProduct.rTensor R (Algebra.ofId K L) (∑ i, x i ⊗ₜ[k] g i) =
        ∑ i, y i ⊗ₜ[k] g i := by simp [y, map_sum]
    rw [← ht] at hredL
    exact isReduced_of_injective
      (Algebra.tensorQuotientTensorEquiv L (∑ i, x i ⊗ₜ[k] g i)).toRingEquiv.toRingHom
      (Algebra.tensorQuotientTensorEquiv L (∑ i, x i ⊗ₜ[k] g i)).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : M →ₐ[K] L ⊗[K] M).toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective)

end KLOS

end
