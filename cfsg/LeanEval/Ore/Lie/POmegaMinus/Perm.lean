module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

/-!
# Involutive permutation matrices
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Permutation matrix of `σ`: `(P v) i = v (σ i)`. -/
@[expose] def permMat (σ : ι → ι) : Matrix ι ι K := fun i j => if σ i = j then 1 else 0

theorem permMat_mul_apply (σ : ι → ι) (M : Matrix ι ι K) (i j : ι) :
    ((permMat σ : Matrix ι ι K) * M) i j = M (σ i) j := by
  simp [Matrix.mul_apply, permMat]

theorem mul_permMat_apply {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) (M : Matrix ι ι K) (i j : ι) :
    (M * (permMat σ : Matrix ι ι K)) i j = M i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permMat, hσ]
  · intro k _ hk
    have : σ k ≠ j := fun h => hk (by rw [← h, hσ])
    simp [permMat, this]
  · simp

theorem permMat_mul_self {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) :
    (permMat σ * permMat σ : Matrix ι ι K) = 1 := by
  ext i j
  rw [permMat_mul_apply]
  simp [permMat, Matrix.one_apply, hσ]

theorem permMat_mul_diag_mul {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) (x : ι → K) :
    ((permMat σ : Matrix ι ι K) * diagonal x * permMat σ) = diagonal (fun i => x (σ i)) := by
  ext i j
  rw [mul_permMat_apply hσ, permMat_mul_apply]
  have hinj : σ i = σ j ↔ i = j := ⟨fun h => by simpa [hσ] using congrArg σ h, fun h => by rw [h]⟩
  simp [Matrix.diagonal_apply, hinj]

/-- The permutation matrix as an element of `GL`. -/
@[expose] def permGL {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) : GL ι K :=
  ⟨permMat σ, permMat σ, permMat_mul_self hσ, permMat_mul_self hσ⟩

theorem coe_permGL {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) :
    ((permGL hσ : GL ι K) : Matrix ι ι K) = permMat σ := rfl

theorem permGL_inv {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) :
    (permGL hσ : GL ι K)⁻¹ = permGL hσ := rfl

theorem permMat_mulVec (σ : ι → ι) (v : ι → K) (i : ι) :
    (permMat σ *ᵥ v) i = v (σ i) := by
  simp [Matrix.mulVec, dotProduct, permMat]

end CFSG.LeanEval.Ore.OmegaMinus
