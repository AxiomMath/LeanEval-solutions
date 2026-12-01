module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lemma 7 assembly (part A): block-diagonal triangular data in `Fin (m + k)`, rescaling
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K]

/-- reindex a `Fin m ⊕ Fin k` matrix to `Fin (m + k)` -/
@[expose] def reix {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) :
    Matrix (Fin (m + k)) (Fin (m + k)) K := A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

@[simp] theorem reix_cc {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) (i j : Fin m) :
    reix A (Fin.castAdd k i) (Fin.castAdd k j) = A (Sum.inl i) (Sum.inl j) := by
  simp [reix]
@[simp] theorem reix_cn {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) (i : Fin m) (j : Fin k) :
    reix A (Fin.castAdd k i) (Fin.natAdd m j) = A (Sum.inl i) (Sum.inr j) := by
  simp [reix]
@[simp] theorem reix_nc {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) (i : Fin k) (j : Fin m) :
    reix A (Fin.natAdd m i) (Fin.castAdd k j) = A (Sum.inr i) (Sum.inl j) := by
  simp [reix]
@[simp] theorem reix_nn {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) (i j : Fin k) :
    reix A (Fin.natAdd m i) (Fin.natAdd m j) = A (Sum.inr i) (Sum.inr j) := by
  simp [reix]

theorem det_reix {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K) :
    (reix A).det = A.det := Matrix.det_submatrix_equiv_self _ _

theorem fin_add_cases {m k : ℕ} {P : Fin (m + k) → Prop} (h1 : ∀ i : Fin m, P (Fin.castAdd k i))
    (h2 : ∀ i : Fin k, P (Fin.natAdd m i)) : ∀ i, P i := by
  intro i
  induction i using Fin.addCases with
  | left i => exact h1 i
  | right i => exact h2 i

section Rescale

variable {m : ℕ}

/-- rescale the first diagonal entries: `L' U' = L U`, `det U' = c det U` -/
theorem rescale (hm : 0 < m) (L U : Matrix (Fin m) (Fin m) K) {c : K} (hc : c ≠ 0)
    (hL : ∀ i j, i < j → L i j = 0) (hU : ∀ i j, j < i → U i j = 0)
    (hLd : ∀ i, L i i ≠ 0) (hUd : ∀ i, U i i ≠ 0) :
    ∃ L' U' : Matrix (Fin m) (Fin m) K, L' * U' = L * U ∧ U'.det = c * U.det ∧
      (∀ i j, i < j → L' i j = 0) ∧ (∀ i j, j < i → U' i j = 0) ∧
      (∀ i, L' i i ≠ 0) ∧ (∀ i, U' i i ≠ 0) := by
  set z : Fin m := ⟨0, hm⟩ with hz
  set d : Fin m → K := fun i => if i = z then c else 1 with hd
  set d' : Fin m → K := fun i => if i = z then c⁻¹ else 1 with hd'
  have hdd : ∀ i, d i ≠ 0 := fun i => by by_cases h : i = z <;> simp [hd, h, hc]
  have hdd' : ∀ i, d' i ≠ 0 := fun i => by by_cases h : i = z <;> simp [hd', h, hc]
  refine ⟨L * diagonal d', diagonal d * U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d'), Matrix.diagonal_mul_diagonal]
    have : (fun i => d' i * d i) = fun _ => 1 := by
      funext i; by_cases h : i = z <;> simp [hd, hd', h, hc]
    rw [this]; simp
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    simp [hd]
  · intro i j h; simp [Matrix.mul_diagonal, hL i j h]
  · intro i j h; simp [Matrix.diagonal_mul, hU i j h]
  · intro i; simp [Matrix.mul_diagonal, hLd i, hdd' i]
  · intro i; simp [Matrix.diagonal_mul, hUd i, hdd i]

end Rescale

end CFSG.LeanEval.Ore.GLNielsen
