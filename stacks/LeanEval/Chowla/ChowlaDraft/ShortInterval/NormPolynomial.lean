module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The norm form on an interval is a polynomial in the coefficients

For `E : R[X]` monic of degree `m`, `a : R[X]` and `t : ℕ`, the norm of `a + ∑ vᵢ Xⁱ` in `R[X] ⧸ (E)`
is the evaluation at `v` of a polynomial `intervalNormPoly E a t` of total degree `≤ m`, compatible with
base change.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The norm of the class of `f` in `R[X] ⧸ (E)` is the determinant of multiplication by `f`
in the basis `1, X, …, X^{m-1}`. -/
theorem norm_mk_eq_det {E : R[X]} (hE : E.Monic) (f : R[X]) :
    Algebra.norm R (Ideal.Quotient.mk (Ideal.span {E}) f) =
      Matrix.det (Matrix.of fun (i j : Fin E.natDegree) => ((f * X ^ (j : ℕ)) %ₘ E).coeff i) := by
  haveI := hE.free_quotient
  haveI := hE.finite_quotient
  have h := Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hE).basis
    (AdjoinRoot.mk E f)
  refine h.trans (congrArg Matrix.det ?_)
  ext i j
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, AdjoinRoot.modByMonicHom_mk,
    AdjoinRoot.powerBasis'_gen]
  rw [show AdjoinRoot.mk E f * AdjoinRoot.root E ^ (j : ℕ) = AdjoinRoot.mk E (f * X ^ (j : ℕ))
    by simp [AdjoinRoot.mk_X]]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hE _ _).trans
    (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

/-- The matrix whose determinant is `intervalNormPoly`. -/
noncomputable def intervalNormMatrix (m : ℕ) (E a : R[X]) (t : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin t) R) :=
  Matrix.of fun i j => MvPolynomial.C (((a * X ^ (j : ℕ)) %ₘ E).coeff i) +
    ∑ k : Fin t, MvPolynomial.X k * MvPolynomial.C ((X ^ ((k : ℕ) + j) %ₘ E).coeff i)

/-- The norm of `a + ∑ vᵢ Xⁱ` in `R[X] ⧸ (E)` as a polynomial in `v`. -/
noncomputable def intervalNormPoly (E a : R[X]) (t : ℕ) : MvPolynomial (Fin t) R :=
  (intervalNormMatrix E.natDegree E a t).det

/-- The `(i, j)` entry of `intervalNormMatrix` at `v` is the `i`-th coefficient of `((a + ∑ vₖ Xᵏ) * Xʲ) %ₘ E`. -/
theorem eval_intervalNormMatrix {E : R[X]} (hE : E.Monic) (a : R[X]) {t : ℕ} (v : Fin t → R)
    {m : ℕ} (i j : Fin m) :
    MvPolynomial.eval v (intervalNormMatrix m E a t i j) =
      (((a + ∑ k : Fin t, C (v k) * X ^ (k : ℕ)) * X ^ (j : ℕ)) %ₘ E).coeff i := by
  have : (a + ∑ k : Fin t, C (v k) * X ^ (k : ℕ)) * X ^ (j : ℕ) =
      a * X ^ (j : ℕ) + ∑ k : Fin t, v k • X ^ ((k : ℕ) + j) := by
    simp [add_mul, Finset.sum_mul, pow_add, mul_assoc, Polynomial.smul_eq_C_mul, mul_left_comm]
  have hs : (∑ k : Fin t, v k • X ^ ((k : ℕ) + j)) %ₘ E =
      ∑ k : Fin t, v k • (X ^ ((k : ℕ) + j) %ₘ E) := by
    refine (map_sum (Polynomial.modByMonicHom E) _ _).trans
      (Finset.sum_congr rfl fun k _ => ?_)
    exact (Polynomial.modByMonicHom E).map_smul _ _
  rw [this, Polynomial.add_modByMonic, hs]
  simp [intervalNormMatrix, Polynomial.coeff_C_mul, Polynomial.smul_eq_C_mul, mul_comm]

/-- Evaluation of `intervalNormPoly` is the norm. -/
theorem eval_intervalNormPoly {E : R[X]} (hE : E.Monic) (a : R[X]) {t : ℕ} (v : Fin t → R) :
    MvPolynomial.eval v (intervalNormPoly E a t) =
      Algebra.norm R (Ideal.Quotient.mk (Ideal.span {E})
        (a + ∑ i, C (v i) * X ^ (i : ℕ))) := by
  rw [norm_mk_eq_det hE, intervalNormPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [eval_intervalNormMatrix hE]

/-- Compatibility with base change. -/
theorem map_intervalNormPoly {E : R[X]} (hE : E.Monic) (a : R[X]) (t : ℕ) (φ : R →+* S) :
    MvPolynomial.map φ (intervalNormPoly E a t) =
      intervalNormPoly (E.map φ) (a.map φ) t := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have hn : (E.map φ).natDegree = E.natDegree := hE.natDegree_map φ
  rw [intervalNormPoly, intervalNormPoly, hn, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  have h1 : ∀ p : R[X], φ ((p %ₘ E).coeff i) = ((p.map φ) %ₘ (E.map φ)).coeff i := by
    intro p
    rw [← Polynomial.map_modByMonic φ hE, Polynomial.coeff_map]
  simp [intervalNormMatrix, h1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Every entry of `intervalNormMatrix` has total degree at most `1` in the variables `v`. -/
theorem totalDegree_intervalNormMatrix_le (m : ℕ) (E a : R[X]) (t : ℕ) (i j : Fin m) :
    (intervalNormMatrix m E a t i j).totalDegree ≤ 1 := by
  unfold intervalNormMatrix
  simp only [Matrix.of_apply]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rcases subsingleton_or_nontrivial R with hR | hR
    · simp [Subsingleton.elim (MvPolynomial.X k : MvPolynomial (Fin t) R) 0]
    · simp [MvPolynomial.totalDegree_X]

/-- The norm polynomial `intervalNormPoly E a t` has total degree at most `deg E`. -/
theorem totalDegree_intervalNormPoly_le (E a : R[X]) (t : ℕ) :
    (intervalNormPoly E a t).totalDegree ≤ E.natDegree := by
  unfold intervalNormPoly
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (intervalNormMatrix E.natDegree E a t (σ i) i).totalDegree
      ≤ ∑ _i : Fin E.natDegree, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_intervalNormMatrix_le _ _ _ _ _ _
    _ = E.natDegree := by simp

end ChowlaAndTwinPrimeOverFqT
