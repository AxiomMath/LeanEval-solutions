module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Model

/-!
# `3 × 3` block matrices on `ι ⊕ Unit ⊕ ι` (odd-dimensional `SU`, node `wSU-odd-blk3`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block matrix with blocks of sizes `ι, 1, ι`. Row/column vectors for the `1`-blocks. -/
@[expose] def blk3 (a11 : Matrix ι ι F) (a12 : ι → F) (a13 : Matrix ι ι F)
    (a21 : ι → F) (a22 : F) (a23 : ι → F)
    (a31 : Matrix ι ι F) (a32 : ι → F) (a33 : Matrix ι ι F) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F :=
  Matrix.of fun x y =>
    match x, y with
    | .inl i, .inl j => a11 i j
    | .inl i, .inr (.inl _) => a12 i
    | .inl i, .inr (.inr j) => a13 i j
    | .inr (.inl _), .inl j => a21 j
    | .inr (.inl _), .inr (.inl _) => a22
    | .inr (.inl _), .inr (.inr j) => a23 j
    | .inr (.inr i), .inl j => a31 i j
    | .inr (.inr i), .inr (.inl _) => a32 i
    | .inr (.inr i), .inr (.inr j) => a33 i j

theorem blk3_mul (a11 : Matrix ι ι F) (a12 : ι → F) (a13 : Matrix ι ι F)
    (a21 : ι → F) (a22 : F) (a23 : ι → F) (a31 : Matrix ι ι F) (a32 : ι → F) (a33 : Matrix ι ι F)
    (b11 : Matrix ι ι F) (b12 : ι → F) (b13 : Matrix ι ι F)
    (b21 : ι → F) (b22 : F) (b23 : ι → F) (b31 : Matrix ι ι F) (b32 : ι → F) (b33 : Matrix ι ι F) :
    blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * blk3 b11 b12 b13 b21 b22 b23 b31 b32 b33 =
      blk3 (a11 * b11 + vecMulVec a12 b21 + a13 * b31)
        (a11 *ᵥ b12 + b22 • a12 + a13 *ᵥ b32)
        (a11 * b13 + vecMulVec a12 b23 + a13 * b33)
        (a21 ᵥ* b11 + a22 • b21 + a23 ᵥ* b31)
        (a21 ⬝ᵥ b12 + a22 * b22 + a23 ⬝ᵥ b32)
        (a21 ᵥ* b13 + a22 • b23 + a23 ᵥ* b33)
        (a31 * b11 + vecMulVec a32 b21 + a33 * b31)
        (a31 *ᵥ b12 + b22 • a32 + a33 *ᵥ b32)
        (a31 * b13 + vecMulVec a32 b23 + a33 * b33) := by
  ext x y
  rcases x with i | _ | i <;> rcases y with j | _ | j <;>
    simp [blk3, Matrix.mul_apply, Fintype.sum_sum_type, vecMulVec_apply, Matrix.mulVec,
      Matrix.vecMul, dotProduct, add_assoc, mul_comm]

theorem blk3_inj {a11 b11 : Matrix ι ι F} {a12 b12 : ι → F} {a13 b13 : Matrix ι ι F}
    {a21 b21 : ι → F} {a22 b22 : F} {a23 b23 : ι → F}
    {a31 b31 : Matrix ι ι F} {a32 b32 : ι → F} {a33 b33 : Matrix ι ι F}
    (h : blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33 = blk3 b11 b12 b13 b21 b22 b23 b31 b32 b33) :
    a11 = b11 ∧ a12 = b12 ∧ a13 = b13 ∧ a21 = b21 ∧ a22 = b22 ∧ a23 = b23 ∧ a31 = b31 ∧
      a32 = b32 ∧ a33 = b33 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simpa [blk3] using congrFun (congrFun h (.inl i)) (.inl j)
  · ext i; simpa [blk3] using congrFun (congrFun h (.inl i)) (.inr (.inl ()))
  · ext i j; simpa [blk3] using congrFun (congrFun h (.inl i)) (.inr (.inr j))
  · ext j; simpa [blk3] using congrFun (congrFun h (.inr (.inl ()))) (.inl j)
  · simpa [blk3] using congrFun (congrFun h (.inr (.inl ()))) (.inr (.inl ()))
  · ext j; simpa [blk3] using congrFun (congrFun h (.inr (.inl ()))) (.inr (.inr j))
  · ext i j; simpa [blk3] using congrFun (congrFun h (.inr (.inr i))) (.inl j)
  · ext i; simpa [blk3] using congrFun (congrFun h (.inr (.inr i))) (.inr (.inl ()))
  · ext i j; simpa [blk3] using congrFun (congrFun h (.inr (.inr i))) (.inr (.inr j))

/-- Every matrix is the block matrix of its blocks. -/
theorem blk3_eta (M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) :
    M = blk3 (fun i j => M (.inl i) (.inl j)) (fun i => M (.inl i) (.inr (.inl ())))
      (fun i j => M (.inl i) (.inr (.inr j))) (fun j => M (.inr (.inl ())) (.inl j))
      (M (.inr (.inl ())) (.inr (.inl ()))) (fun j => M (.inr (.inl ())) (.inr (.inr j)))
      (fun i j => M (.inr (.inr i)) (.inl j)) (fun i => M (.inr (.inr i)) (.inr (.inl ())))
      (fun i j => M (.inr (.inr i)) (.inr (.inr j))) := by
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3]

theorem blk3_one : (1 : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) =
    blk3 1 0 0 0 1 0 0 0 1 := by
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;>
    simp [blk3, Matrix.one_apply]

theorem cj_blk3 (σ : F ≃+* F) (a11 : Matrix ι ι F) (a12 : ι → F) (a13 : Matrix ι ι F)
    (a21 : ι → F) (a22 : F) (a23 : ι → F) (a31 : Matrix ι ι F) (a32 : ι → F) (a33 : Matrix ι ι F) :
    cj σ (blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33) =
      blk3 (cj σ a11) (fun i => σ (a21 i)) (cj σ a31) (fun i => σ (a12 i)) (σ a22)
        (fun i => σ (a32 i)) (cj σ a13) (fun i => σ (a23 i)) (cj σ a33) := by
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3, cj]

theorem det_blk3_upper (a11 : Matrix ι ι F) (a12 : ι → F) (a13 : Matrix ι ι F) (a22 : F)
    (a23 : ι → F) (a33 : Matrix ι ι F) :
    (blk3 a11 a12 a13 0 a22 a23 0 0 a33).det = a11.det * (a22 * a33.det) := by
  have : blk3 a11 a12 a13 0 a22 a23 0 0 a33 =
      fromBlocks a11 (Matrix.of fun i (y : Unit ⊕ ι) => Sum.elim (fun _ => a12 i) (a13 i) y) 0
        (fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a22) (Matrix.of fun (_ : Unit) j => a23 j)
          0 a33) := by
    ext x y
    rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3]
  rw [this, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  simp

theorem det_blk3_lower (a11 : Matrix ι ι F) (a21 : ι → F) (a22 : F)
    (a31 : Matrix ι ι F) (a32 : ι → F) (a33 : Matrix ι ι F) :
    (blk3 a11 0 0 a21 a22 0 a31 a32 a33).det = a11.det * (a22 * a33.det) := by
  have : (blk3 a11 0 0 a21 a22 0 a31 a32 a33)ᵀ = blk3 a11ᵀ a21 a31ᵀ 0 a22 a32 0 0 a33ᵀ := by
    ext x y
    rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3]
  rw [← det_transpose, this, det_blk3_upper]
  simp

/-- Closing tactic for the componentwise goals produced by `congr 1` on `blk3` equalities. -/
macro "blk_close" : tactic => `(tactic| (
  all_goals first
    | (simp; done)
    | (simp [add_comm]; done)
    | (ext x; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, vecMulVec_apply]; done)
    | (ext x; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, vecMulVec_apply]; ring)
    | (ext x y; simp [vecMulVec_apply, Matrix.mul_apply]; done)
    | (ext x y; simp [vecMulVec_apply, Matrix.mul_apply]; ring)
    | skip))

end NikolovSegal.Quasisimple.Width.SU
