module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The norm polynomial of an extension element

Defines `normLinearPolynomial F K x`, the characteristic polynomial of multiplication by `x` on `K` (the polynomial norm of `T - x`), and shows it is monic of degree `[K:F]` and a power of the minimal polynomial of `x`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial Module IntermediateField
open scoped Polynomial Classical BigOperators
noncomputable section

/-- The characteristic polynomial of a block diagonal matrix is the product of those of its blocks. -/
theorem matrix_charpoly_blockDiagonal {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (M : κ → Matrix ι ι R) :
    (Matrix.blockDiagonal M).charpoly=∏ k, (M k).charpoly := by
  have hc : (Matrix.blockDiagonal M).charmatrix=
      Matrix.blockDiagonal (fun k => (M k).charmatrix) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k=l
    · subst l
      simp [Matrix.charmatrix,Matrix.blockDiagonal_apply,Matrix.scalar_apply,Matrix.diagonal]
    · simp [Matrix.charmatrix,Matrix.blockDiagonal_apply,Matrix.scalar_apply,Matrix.diagonal,h]
  simp only [Matrix.charpoly,hc,Matrix.det_blockDiagonal]

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- The polynomial norm of T−x, defined by the multiplication characteristic polynomial. -/
def normLinearPolynomial (x : K) : F[X] := (Algebra.lmul F K x).charpoly

/-- The norm polynomial is monic. -/
@[simp] theorem normLinearPolynomial_monic (x : K) : (normLinearPolynomial F K x).Monic :=
  LinearMap.charpoly_monic _

/-- The norm polynomial has degree equal to the extension degree `[K:F]`. -/
@[simp] theorem normLinearPolynomial_natDegree (x : K) :
    (normLinearPolynomial F K x).natDegree=finrank F K :=
  LinearMap.charpoly_natDegree _

/-- Every extension element has a minimal polynomial of positive degree. -/
theorem extension_minpoly_natDegree_pos (x : K) : 0<(minpoly F x).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)

/-- The minimal-polynomial degree divides the extension degree. -/
theorem extension_minpoly_natDegree_dvd (x : K) : (minpoly F x).natDegree∣finrank F K :=
  minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)

/-- A tower basis repeats the simple-extension characteristic polynomial. -/
theorem normLinearPolynomial_eq_minpoly_pow_adjoin (x : K) :
    normLinearPolynomial F K x=(minpoly F x)^finrank F⟮x⟯ K := by
  let hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let b := Module.Free.chooseBasis F⟮x⟯ K
  rw [normLinearPolynomial,←LinearMap.charpoly_toMatrix _ (pb.basis.smulTower b)]
  change (Algebra.leftMulMatrix (pb.basis.smulTower b) x).charpoly=_
  have he := Algebra.smulTower_leftMulMatrix_algebraMap pb.basis b (AdjoinSimple.gen F x)
  rw [AdjoinSimple.algebraMap_gen] at he
  rw [he,matrix_charpoly_blockDiagonal]
  have hp := charpoly_leftMulMatrix pb
  rw [show pb.gen=AdjoinSimple.gen F x from adjoin.powerBasis_gen hx] at hp
  simp only [hp,Finset.prod_const,Finset.card_univ,
    ←Module.finrank_eq_card_chooseBasisIndex,minpoly_gen]

/-- The characteristic polynomial is the minimal polynomial to the exact multiplicity. -/
theorem normLinearPolynomial_eq_minpoly_pow (x : K) :
    normLinearPolynomial F K x=(minpoly F x)^(finrank F K/(minpoly F x).natDegree) := by
  rw [normLinearPolynomial_eq_minpoly_pow_adjoin]
  congr 1
  have ht := finrank_mul_finrank F F⟮x⟯ K
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)] at ht
  exact (Nat.div_eq_of_eq_mul_left (extension_minpoly_natDegree_pos F K x) (by simpa only [Nat.mul_comm] using ht.symm)).symm

/-- Evaluating the norm polynomial is the ordinary field norm of the linear factor. -/
theorem normLinearPolynomial_eval (x : K) (t : F) :
    (normLinearPolynomial F K x).eval t=Algebra.norm F (algebraMap F K t-x) := by
  rw [normLinearPolynomial,LinearMap.eval_charpoly,Algebra.norm_apply,
    map_sub (Algebra.lmul F K),AlgHom.commutes]

/-- For a base-field element every conjugate is the same linear polynomial. -/
theorem normLinearPolynomial_algebraMap (x : F) :
    normLinearPolynomial F K (algebraMap F K x)=(X-C x)^finrank F K := by
  rw [normLinearPolynomial_eq_minpoly_pow,minpoly.eq_X_sub_C,natDegree_X_sub_C,Nat.div_one]

/-- The norm polynomial of zero is `X ^ [K:F]`. -/
@[simp] theorem normLinearPolynomial_zero :
    normLinearPolynomial F K 0=X^finrank F K := by
  simpa using normLinearPolynomial_algebraMap F K 0

end
end ChowlaAndTwinPrimeOverFqT
