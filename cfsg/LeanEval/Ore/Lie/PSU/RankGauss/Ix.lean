module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# Three-block matrices on `Unit ⊕ Fin k ⊕ Unit`
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- index type for the Levi decomposition: `e₀`, the middle `Fin k`, `e_last` -/
abbrev Ix (k : ℕ) : Type := Unit ⊕ Fin k ⊕ Unit

/-- three-block matrix -/
@[expose] def blk3 {k : ℕ} (a11 : K) (a12 : Fin k → K) (a13 : K) (a21 : Fin k → K)
    (a22 : Matrix (Fin k) (Fin k) K) (a23 : Fin k → K) (a31 : K) (a32 : Fin k → K) (a33 : K) :
    Matrix (Ix k) (Ix k) K :=
  Matrix.of fun i j =>
    match i, j with
    | .inl _, .inl _ => a11
    | .inl _, .inr (.inl b) => a12 b
    | .inl _, .inr (.inr _) => a13
    | .inr (.inl a), .inl _ => a21 a
    | .inr (.inl a), .inr (.inl b) => a22 a b
    | .inr (.inl a), .inr (.inr _) => a23 a
    | .inr (.inr _), .inl _ => a31
    | .inr (.inr _), .inr (.inl b) => a32 b
    | .inr (.inr _), .inr (.inr _) => a33

theorem blk3_ext {k : ℕ} {M : Matrix (Ix k) (Ix k) K} :
    M = blk3 (M (.inl ()) (.inl ())) (fun b => M (.inl ()) (.inr (.inl b))) (M (.inl ()) (.inr (.inr ())))
      (fun a => M (.inr (.inl a)) (.inl ())) (fun a b => M (.inr (.inl a)) (.inr (.inl b)))
      (fun a => M (.inr (.inl a)) (.inr (.inr ()))) (M (.inr (.inr ())) (.inl ()))
      (fun b => M (.inr (.inr ())) (.inr (.inl b))) (M (.inr (.inr ())) (.inr (.inr ()))) := by
  ext i j
  rcases i with ⟨⟩ | ⟨a⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨b⟩ | ⟨⟩ <;> rfl

theorem blk3_inj {k : ℕ} {a11 a11' : K} {a12 a12' : Fin k → K} {a13 a13' : K} {a21 a21' : Fin k → K}
    {a22 a22' : Matrix (Fin k) (Fin k) K} {a23 a23' : Fin k → K} {a31 a31' : K}
    {a32 a32' : Fin k → K} {a33 a33' : K}
    (h : blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33 = blk3 a11' a12' a13' a21' a22' a23' a31' a32' a33') :
    a11 = a11' ∧ a12 = a12' ∧ a13 = a13' ∧ a21 = a21' ∧ a22 = a22' ∧ a23 = a23' ∧ a31 = a31' ∧
      a32 = a32' ∧ a33 = a33' := by
  have e := fun i j => congrFun (congrFun h i) j
  refine ⟨e (.inl ()) (.inl ()), funext fun b => e (.inl ()) (.inr (.inl b)), e (.inl ()) (.inr (.inr ())),
    funext fun a => e (.inr (.inl a)) (.inl ()), ?_, funext fun a => e (.inr (.inl a)) (.inr (.inr ())),
    e (.inr (.inr ())) (.inl ()), funext fun b => e (.inr (.inr ())) (.inr (.inl b)),
    e (.inr (.inr ())) (.inr (.inr ()))⟩
  ext a b; exact e (.inr (.inl a)) (.inr (.inl b))

/-- multiplication of three-block matrices -/
theorem blk3_mul {k : ℕ} (a11 : K) (a12 : Fin k → K) (a13 : K) (a21 : Fin k → K)
    (a22 : Matrix (Fin k) (Fin k) K) (a23 : Fin k → K) (a31 : K) (a32 : Fin k → K) (a33 : K)
    (b11 : K) (b12 : Fin k → K) (b13 : K) (b21 : Fin k → K)
    (b22 : Matrix (Fin k) (Fin k) K) (b23 : Fin k → K) (b31 : K) (b32 : Fin k → K) (b33 : K) :
    blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * blk3 b11 b12 b13 b21 b22 b23 b31 b32 b33 =
    blk3 (a11 * b11 + a12 ⬝ᵥ b21 + a13 * b31)
      (fun j => a11 * b12 j + (a12 ᵥ* b22) j + a13 * b32 j)
      (a11 * b13 + a12 ⬝ᵥ b23 + a13 * b33)
      (fun i => a21 i * b11 + (a22 *ᵥ b21) i + a23 i * b31)
      (Matrix.of fun i j => a21 i * b12 j + (a22 * b22) i j + a23 i * b32 j)
      (fun i => a21 i * b13 + (a22 *ᵥ b23) i + a23 i * b33)
      (a31 * b11 + a32 ⬝ᵥ b21 + a33 * b31)
      (fun j => a31 * b12 j + (a32 ᵥ* b22) j + a33 * b32 j)
      (a31 * b13 + a32 ⬝ᵥ b23 + a33 * b33) := by
  ext i j
  rcases i with ⟨⟩ | ⟨a⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨b⟩ | ⟨⟩ <;>
    simp [blk3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] <;> ring

theorem blk3_one {k : ℕ} : (1 : Matrix (Ix k) (Ix k) K) =
    blk3 1 0 0 0 1 0 0 0 1 := by
  ext i j
  rcases i with ⟨⟩ | ⟨a⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨b⟩ | ⟨⟩ <;>
    simp [blk3, Matrix.one_apply]

end CFSG.LeanEval.Ore.SUn
