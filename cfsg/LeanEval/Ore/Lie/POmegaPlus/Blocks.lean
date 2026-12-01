module

public import LeanEval.Ore.Lie.POmegaPlus.Normalizes
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block matrices over the hyperbolic index `Fin n ⊕ Fin n`

Isometries of `StatedQuadPlus n K` given by blocks: unipotent `fromBlocks 1 B 0 1`
(`B` alternating), Levi `fromBlocks (P⁻¹)ᵀ 0 0 P`, and the facts used to factor an isometry
with bottom-right block `1`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `B` is alternating: `yᵀ B y = 0` for all `y`. -/
@[expose] def Alt (B : Matrix (Fin n) (Fin n) K) : Prop := ∀ y : Fin n → K, y ⬝ᵥ (B *ᵥ y) = 0

theorem quadPlus_elim (x y : Fin n → K) : StatedQuadPlus n K (Sum.elim x y) = x ⬝ᵥ y := rfl

theorem sum_elim_eta (v : Fin n ⊕ Fin n → K) : Sum.elim (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i)) = v := by
  funext i; cases i <;> rfl

/-- Isometry of a block matrix, in terms of `x, y`. -/
theorem iso_fromBlocks_iff (A B C D : Matrix (Fin n) (Fin n) K) :
    (∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K ((fromBlocks A B C D) *ᵥ v) = StatedQuadPlus n K v) ↔
    ∀ x y : Fin n → K, (A *ᵥ x + B *ᵥ y) ⬝ᵥ (C *ᵥ x + D *ᵥ y) = x ⬝ᵥ y := by
  constructor
  · intro h x y
    have := h (Sum.elim x y)
    rwa [fromBlocks_mulVec, quadPlus_elim, quadPlus_elim] at this
  · intro h v
    rw [← sum_elim_eta v, fromBlocks_mulVec, quadPlus_elim, quadPlus_elim]
    exact h _ _

theorem mulVec_dotProduct' (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

theorem eq_zero_of_dot (N : Matrix (Fin n) (Fin n) K) (h : ∀ x y : Fin n → K, x ⬝ᵥ (N *ᵥ y) = 0) :
    N = 0 := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

theorem Alt.transpose_eq_neg {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) : Bᵀ = -B := by
  have : B + Bᵀ = 0 := by
    apply eq_zero_of_dot
    intro x y
    have h1 := hB (x + y)
    have h2 := hB x
    have h3 := hB y
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
    have h4 : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ y) := by
      rw [dotProduct_comm, mulVec_dotProduct']
    rw [Matrix.add_mulVec, dotProduct_add, ← h4]
    rw [h2, h3, zero_add, add_zero] at h1
    rw [add_comm]; exact h1
  exact eq_neg_of_add_eq_zero_right this

/-- Factorisation data of an isometry with bottom-right block `1`. -/
theorem iso_fromBlocks_one {A B C : Matrix (Fin n) (Fin n) K}
    (h : ∀ v : Fin n ⊕ Fin n → K,
      StatedQuadPlus n K ((fromBlocks A B C 1) *ᵥ v) = StatedQuadPlus n K v) :
    Alt B ∧ A = 1 + B * C := by
  rw [iso_fromBlocks_iff] at h
  simp only [Matrix.one_mulVec] at h
  have hB : Alt B := by
    intro y
    have := h 0 y
    simpa [dotProduct_comm] using this
  refine ⟨hB, ?_⟩
  have key : Aᵀ + Cᵀ * B = 1 := by
    have : Aᵀ + Cᵀ * B - 1 = 0 := by
      apply eq_zero_of_dot
      intro x y
      have h1 := h x y
      have h2 := h x 0
      have h3 := h 0 y
      simp only [Matrix.mulVec_zero, add_zero, zero_add, dotProduct_zero, zero_dotProduct] at h2 h3
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h1
      have e1 : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := mulVec_dotProduct' A x y
      have e2 : (B *ᵥ y) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * B) *ᵥ y) := by
        rw [dotProduct_comm, mulVec_dotProduct', Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.one_mulVec,
        ← e1, ← e2]
      rw [h2, h3, zero_add, add_zero] at h1
      linear_combination h1
    exact sub_eq_zero.mp this
  have hBT := hB.transpose_eq_neg
  have := congrArg Matrix.transpose key
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one, hBT] at this
  rw [neg_mul] at this
  calc A = (A + -(B * C)) + B * C := by abel
    _ = 1 + B * C := by rw [this]

end CFSG.LeanEval.Ore
