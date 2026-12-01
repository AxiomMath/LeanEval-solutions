module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Determinant of a block-diagonal matrix with blocks of varying sizes
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Separate the first block of a sigma type over `Fin (r+1)`. -/
@[expose] def sigmaFinSucc {r : ℕ} (d : Fin (r + 1) → ℕ) :
    (Σ i : Fin (r + 1), Fin (d i)) ≃ Fin (d 0) ⊕ (Σ i : Fin r, Fin (d i.succ)) where
  toFun x := Fin.cases (motive := fun i => Fin (d i) → Fin (d 0) ⊕ (Σ i : Fin r, Fin (d i.succ)))
    (fun a => Sum.inl a) (fun i a => Sum.inr ⟨i, a⟩) x.1 x.2
  invFun := Sum.elim (fun a => (⟨0, a⟩ : Σ i : Fin (r + 1), Fin (d i)))
    (fun x => (⟨x.1.succ, x.2⟩ : Σ i : Fin (r + 1), Fin (d i)))
  left_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases <;> rfl
  right_inv := by
    rintro (a | ⟨i, a⟩) <;> rfl

theorem det_blockDiagonal'' {K : Type*} [CommRing K] :
    ∀ (r : ℕ) (d : Fin r → ℕ) (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
      (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  intro r
  induction r with
  | zero =>
    intro d M
    simp [Matrix.det_isEmpty]
  | succ r ih =>
    intro d M
    rw [← Matrix.det_reindex_self (sigmaFinSucc d)]
    have h : Matrix.reindex (sigmaFinSucc d) (sigmaFinSucc d) (Matrix.blockDiagonal' M) =
        Matrix.fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' fun i : Fin r => M i.succ) := by
      ext x y
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
      · simp [sigmaFinSucc]
      · simp [sigmaFinSucc, Matrix.blockDiagonal'_apply] <;>
          (intro h; first | exact absurd h (Fin.succ_ne_zero _) | exact absurd h.symm (Fin.succ_ne_zero _))
      · simp [sigmaFinSucc, Matrix.blockDiagonal'_apply] <;>
          (intro h; first | exact absurd h (Fin.succ_ne_zero _) | exact absurd h.symm (Fin.succ_ne_zero _))
      · simp [sigmaFinSucc, Matrix.blockDiagonal'_apply]
    rw [h, Matrix.det_fromBlocks_zero₂₁, ih, Fin.prod_univ_succ]

end CFSG.LeanEval.Ore.ExcResidue
