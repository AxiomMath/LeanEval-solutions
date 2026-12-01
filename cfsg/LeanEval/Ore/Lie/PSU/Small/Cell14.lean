module

public import LeanEval.Ore.Lie.PSU.Small.Cell13

/-!
# Block LDU for unitary matrices with invertible `D`-block (even `n`, block level)

`g = [[A,B],[C,D]]` unitary for `Jb J` with `D` invertible factors as
`[[1,X],[0,1]] · diag(S, D) · [[1,0],[Y,1]]` with `X = B D⁻¹`, `Y = D⁻¹ C`, `S = A - X C`;
`J X + X^† J = 0`, `J Y + Y^† J = 0`, and `D = J (S^†)⁻¹ J` (as `D⁻¹ = J S^† J`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ldu_block (J : Matrix ι ι K) (hσ : ∀ x, σ (σ x) = x) (hJ : adjM σ J = J) (hJJ : J * J = 1)
    (A B C D : Matrix ι ι K) (hD : IsUnit D)
    (hg : adjM σ (fromBlocks A B C D) * Jb K J * fromBlocks A B C D = Jb K J) :
    ∃ X Y S Di : Matrix ι ι K, D * Di = 1 ∧ Di * D = 1 ∧ Di = J * adjM σ S * J ∧
      fromBlocks A B C D = fromBlocks 1 X 0 1 * fromBlocks S 0 0 D * fromBlocks 1 0 Y 1 ∧
      J * X + adjM σ X * J = 0 ∧ J * Y + adjM σ Y * J = 0 ∧ adjM σ S * J * D = J ∧ IsUnit S := by
  have hDi := (Matrix.isUnit_iff_isUnit_det D).1 hD
  set Di := D⁻¹ with hDi_def
  have h1 : D * Di = 1 := Matrix.mul_nonsing_inv _ hDi
  have h2 : Di * D = 1 := Matrix.nonsing_inv_mul _ hDi
  have b22 := congrArg Matrix.toBlocks₂₂ hg
  have b12 := congrArg Matrix.toBlocks₁₂ hg
  have b11 := congrArg Matrix.toBlocks₁₁ hg
  simp only [Jb, adjM_fromBlocks, fromBlocks_multiply, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₁₁] at b22 b12 b11
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at b22 b12 b11
  have hDt1 : adjM σ Di * adjM σ D = 1 := by rw [← adjM_mul, h1, adjM_one]
  have hDt2 : adjM σ D * adjM σ Di = 1 := by rw [← adjM_mul, h2, adjM_one]
  set X := B * Di with hX
  set Y := Di * C with hY
  set S := A - X * C with hS
  have F2 : J * X + adjM σ X * J = 0 := by
    have : J * X + adjM σ X * J = adjM σ Di * (adjM σ D * J * B + adjM σ B * J * D) * Di := by
      rw [hX, adjM_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (adjM σ Di) (adjM σ D), hDt1, Matrix.one_mul,
        h1, Matrix.mul_one]
    rw [this, b22]; simp
  have hXJ : adjM σ X * J = -(J * X) := eq_neg_of_add_eq_zero_right F2
  have hXD : X * D = B := by rw [hX, Matrix.mul_assoc, h2, Matrix.mul_one]
  have F3 : adjM σ S * J * D = J := by
    have : adjM σ S * J * D = adjM σ A * J * D - adjM σ C * (adjM σ X * J) * D := by
      rw [hS, adjM_sub, adjM_mul]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [this, hXJ, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
    rw [show adjM σ C * (J * X) * D = adjM σ C * J * B by rw [← hXD]; simp only [Matrix.mul_assoc]]
    rw [add_comm]; exact b12
  have F5 : Di = J * adjM σ S * J := by
    have h3 : adjM σ S * J = J * Di := by
      have := congrArg (fun M => M * Di) F3
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one] at this
      exact this
    calc Di = (J * J) * Di := by rw [hJJ, Matrix.one_mul]
      _ = J * (J * Di) := Matrix.mul_assoc _ _ _
      _ = J * (adjM σ S * J) := by rw [h3]
      _ = J * adjM σ S * J := (Matrix.mul_assoc _ _ _).symm
  have hSC : adjM σ S * J * C + adjM σ C * J * S = 0 := by
    have : adjM σ S * J * C + adjM σ C * J * S =
        (adjM σ C * J * A + adjM σ A * J * C) -
          adjM σ C * (adjM σ X * J + J * X) * C := by
      rw [hS, adjM_sub, adjM_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [this, b11, add_comm (adjM σ X * J), F2]; simp
  have F4 : J * Y + adjM σ Y * J = 0 := by
    have e1 : J * Y = adjM σ S * J * C := by
      rw [hY, F5]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J J, hJJ, Matrix.one_mul]
    have e2 : adjM σ Y * J = adjM σ C * J * S := by
      rw [hY, adjM_mul, F5]
      simp only [adjM_mul, adjM_adjM hσ, hJ, Matrix.mul_assoc]
      rw [hJJ, Matrix.mul_one]
    rw [e1, e2]; exact hSC
  have F1 : fromBlocks A B C D = fromBlocks 1 X 0 1 * fromBlocks S 0 0 D * fromBlocks 1 0 Y 1 := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rw [fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hS, hY, hXD, hX, Matrix.mul_assoc B Di C, sub_add_cancel]
    · rw [hXD]
    · rw [hY, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    · rfl
  have F6 : IsUnit S := by
    have h := congrArg (adjM σ) F3
    rw [adjM_mul, adjM_mul, adjM_adjM hσ, hJ] at h
    have : (J * adjM σ D * J) * S = 1 := by
      calc (J * adjM σ D * J) * S = J * (adjM σ D * J * S) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_assoc, h, hJJ]
    exact unitOf S _ (mul_eq_one_comm.1 this) this
  exact ⟨X, Y, S, Di, h1, h2, F5, F1, F2, F4, F3, F6⟩

end CFSG.LeanEval.Ore.SUn.Cell
