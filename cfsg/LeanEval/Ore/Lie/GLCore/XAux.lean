module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# GLCore: block-matrix auxiliary lemmas

Polynomial-evaluation and transposition lemmas, and the algebra of the lower-left and upper-right block matrices `llBlock`, `urBlock` (intertwining, multiplication, addition).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_matrix_charpoly_x {φ : K[X]} (hm : φ.Monic) :
    ∃ X₀ : Matrix (Fin φ.natDegree) (Fin φ.natDegree) K, X₀.charpoly = φ := by
  have hf : φ ≠ 0 := hm.ne_zero
  let pb := AdjoinRoot.powerBasis hf
  have hdim : pb.dim = φ.natDegree := AdjoinRoot.powerBasis_dim hf
  refine ⟨Matrix.reindex (finCongr hdim) (finCongr hdim) (Algebra.leftMulMatrix pb.basis pb.gen), ?_⟩
  rw [Matrix.charpoly_reindex, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]

theorem aeval_transpose' (M : Matrix ι ι K) (p : K[X]) : aeval Mᵀ p = (aeval M p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_pow]

theorem pow_mul_intertwine {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m m K) (P₀ : Matrix n n K) (k : Matrix m n K) (h : P * k = k * P₀) (e : ℕ) :
    P ^ e * k = k * P₀ ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem llBlock_mul_intertwine (f : K[X]) (P : Matrix m m K) (P₀ : Matrix n n K) (Q : Matrix ι ι K)
    (C : Matrix ι m K) (k : Matrix m n K) (h : P * k = k * P₀) :
    llBlock f P Q C * k = llBlock f P₀ Q (C * k) := by
  unfold llBlock
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc (Q ^ i * C), pow_mul_intertwine P P₀ k h]
  simp only [Matrix.mul_assoc]

theorem llBlock_mul_self (f : K[X]) (P : Matrix m m K) (Q : Matrix ι ι K) (C : Matrix ι m K) :
    llBlock f P Q (C * P) = llBlock f P Q C * P := by
  unfold llBlock
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← pow_succ, ← pow_succ']

theorem urBlock_eq_transpose (f : K[X]) (P : Matrix m m K) (Q : Matrix n n K) (R : Matrix m n K) :
    urBlock f P Q R = (llBlock f Pᵀ Qᵀ Rᵀ)ᵀ := by
  unfold urBlock llBlock
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have : j - 1 - (j - 1 - i) = i := by omega
  simp [Matrix.transpose_mul, Matrix.transpose_pow, this, Matrix.mul_assoc]

theorem llBlock_add (f : K[X]) (P : Matrix m m K) (Q : Matrix ι ι K) (C₁ C₂ : Matrix ι m K) :
    llBlock f P Q (C₁ + C₂) = llBlock f P Q C₁ + llBlock f P Q C₂ := by
  simp [llBlock, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

theorem llBlock_smul (f : K[X]) (P : Matrix m m K) (Q : Matrix ι ι K) (a : K) (C : Matrix ι m K) :
    llBlock f P Q (a • C) = a • llBlock f P Q C := by
  simp [llBlock, Finset.smul_sum, smul_comm a, Matrix.mul_smul, Matrix.smul_mul]

/-- The linear map `k ↦ N * llBlock φ P₀ Q (D * k)`. -/
@[expose] noncomputable def llTM (φ : K[X]) (N Q : Matrix ι ι K) (D : Matrix ι n K)
    (P₀ : Matrix n n K) : Matrix n n K →ₗ[K] Matrix ι n K where
  toFun k := N * llBlock φ P₀ Q (D * k)
  map_add' k₁ k₂ := by simp [Matrix.mul_add, llBlock_add]
  map_smul' a k := by simp [llBlock_smul, Matrix.mul_smul]

theorem llTM_apply (φ : K[X]) (N Q : Matrix ι ι K) (D : Matrix ι n K) (P₀ : Matrix n n K)
    (k : Matrix n n K) : llTM φ N Q D P₀ k = N * llBlock φ P₀ Q (D * k) := rfl

end CFSG.LeanEval.Ore.GLCore
