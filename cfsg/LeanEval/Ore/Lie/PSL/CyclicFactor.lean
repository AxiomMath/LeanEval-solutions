module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Div

/-!
# Cyclic vectors and companion matrices

Krylov matrices, companion matrices, and: two matrices with cyclic vectors and the same
characteristic polynomial are conjugate in `GL_m(K)`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- Krylov matrix: columns `v, M v, …, M^{m-1} v`. -/
@[expose] def krylovMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (M ^ (j : ℕ) *ᵥ v) i

/-- Companion matrix of a polynomial (columns `e_{j+1}`, last column `-coeffs`). -/
@[expose] def companionMat {m : ℕ} (p : K[X]) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if (j : ℕ) + 1 = m then -p.coeff i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- `v` is a cyclic vector for `M`. -/
@[expose] def IsCyclicVec {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K) : Prop :=
  ∀ x, ∃ P : K[X], (aeval M P) *ᵥ v = x

theorem charpoly_relation {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K) :
    M ^ m *ᵥ v = ∑ k : Fin m, (-(M.charpoly.coeff k)) • (M ^ (k : ℕ) *ᵥ v) := by
  have h0 := Matrix.aeval_self_charpoly M
  have hdeg : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
    (by simpa [hdeg] using M.charpoly_monic.coeff_natDegree : M.charpoly.coeff m = 1), one_smul] at h0
  have h1 : M ^ m = -∑ k ∈ Finset.range m, M.charpoly.coeff k • M ^ k := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  rw [h1, Matrix.neg_mulVec, Matrix.sum_mulVec, ← Finset.sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range (fun x => -((M.charpoly.coeff x • M ^ x) *ᵥ v)) m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec, neg_smul]

theorem mul_krylovMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K) :
    M * krylovMat M v = krylovMat M v * companionMat M.charpoly := by
  ext i j
  have hL : (M * krylovMat M v) i j = (M ^ ((j : ℕ) + 1) *ᵥ v) i := by
    show (M *ᵥ (M ^ (j : ℕ) *ᵥ v)) i = _
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [hL]
  by_cases hj : (j : ℕ) + 1 = m
  · rw [hj, charpoly_relation, Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, krylovMat, companionMat, Matrix.of_apply, hj,
      if_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨(j : ℕ) + 1, by omega⟩ : Fin m)]
    · simp [krylovMat, companionMat, hj]
    · intro k _ hk
      have : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [companionMat, hj, this]
    · simp

theorem isUnit_krylovMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K)
    (hv : IsCyclicVec M v) : IsUnit (krylovMat M v) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact isUnit_of_subsingleton _
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro x
  obtain ⟨P, hP⟩ := hv x
  set r := P %ₘ M.charpoly with hr
  have hdeg : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hrdeg : r.natDegree < m := by
    have hne : M.charpoly ≠ 1 := by
      intro h; rw [h, natDegree_one] at hdeg; omega
    rw [← hdeg]
    exact natDegree_modByMonic_lt P M.charpoly_monic hne
  have hPr : aeval M P = aeval M r := by
    have := modByMonic_add_div P M.charpoly
    conv_lhs => rw [← this]
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  refine ⟨fun k => r.coeff k, ?_⟩
  rw [← hP, hPr, aeval_eq_sum_range' hrdeg, Matrix.sum_mulVec]
  ext i
  simp only [krylovMat, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  exact Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    (Fin.sum_univ_eq_sum_range (fun k => r.coeff k * ∑ x_1,
      (M ^ k : Matrix (Fin m) (Fin m) K) i x_1 * v x_1) m)

/-- Two cyclic matrices with the same characteristic polynomial are conjugate in `GL_m(K)`. -/
theorem exists_conj_of_cyclic {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) (v w : Fin m → K)
    (hv : IsCyclicVec M v) (hw : IsCyclicVec N w) (h : M.charpoly = N.charpoly) :
    ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, N = P * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K) := by
  have hKM := isUnit_krylovMat M v hv
  have hKN := isUnit_krylovMat N w hw
  have e1 := mul_krylovMat M v
  have e2 := mul_krylovMat N w
  rw [h] at e1
  set a := hKM.unit with ha
  set b := hKN.unit with hb
  have ha' : (a : Matrix (Fin m) (Fin m) K) = krylovMat M v := rfl
  have hb' : (b : Matrix (Fin m) (Fin m) K) = krylovMat N w := rfl
  have hC : (↑a⁻¹ : Matrix (Fin m) (Fin m) K) * M * (a : Matrix (Fin m) (Fin m) K) = companionMat N.charpoly := by
    rw [mul_assoc, ha', e1, ← ha', ← mul_assoc, Units.inv_mul, one_mul]
  have hN : N = (b : Matrix (Fin m) (Fin m) K) * companionMat N.charpoly * (↑b⁻¹ : Matrix (Fin m) (Fin m) K) := by
    rw [hb', ← e2, mul_assoc, ← hb', Units.mul_inv, mul_one]
  refine ⟨b * a⁻¹, ?_⟩
  rw [Units.val_mul, _root_.mul_inv_rev, inv_inv, Units.val_mul]
  calc N = (b : Matrix (Fin m) (Fin m) K) * companionMat N.charpoly * (↑b⁻¹ : Matrix (Fin m) (Fin m) K) := hN
    _ = _ := by rw [← hC]; simp only [mul_assoc]

end CFSG.LeanEval.Ore
