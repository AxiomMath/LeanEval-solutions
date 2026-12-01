module

public import LeanEval.Ore.Lie.POmegaOdd.Torus
public import LeanEval.Ore.Lie.POmegaOdd.Act

/-!
# The Levi factor `GL_n ↪ SO_{2n+1}` of the maximal parabolic: `Lev(A) = diag(A, A^{-T}, 1)`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `diag(A, B, 1)` on `E ⊕ F ⊕ ⟨z⟩`. -/
@[expose] def levMat (A B : Matrix (Fin n) (Fin n) K) : Matrix (Ix n) (Ix n) K :=
  fun a b => match a, b with
  | .inl i, .inl j => A i j
  | .inr (.inl i), .inr (.inl j) => B i j
  | .inr (.inr ()), .inr (.inr ()) => 1
  | _, _ => 0

theorem levMat_mul (A B A' B' : Matrix (Fin n) (Fin n) K) :
    levMat A B * levMat A' B' = levMat (A * A') (B * B') := by
  ext a b
  rcases a with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩ <;>
    simp [levMat, Matrix.mul_apply, Fintype.sum_sum_type]

theorem levMat_one : levMat (1 : Matrix (Fin n) (Fin n) K) 1 = 1 := by
  ext a b
  rcases a with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩ <;>
    simp [levMat, Matrix.one_apply]

/-- `Lev(A) = diag(A, A^{-T}, 1)`. -/
@[expose] noncomputable def lev (A : GL (Fin n) K) : GL (Ix n) K :=
  ⟨levMat (A : Matrix _ _ K) ((A⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀ,
   levMat ((A⁻¹ : GL (Fin n) K) : Matrix _ _ K) (A : Matrix _ _ K)ᵀ, by
    rw [levMat_mul, ← Matrix.transpose_mul]
    simp [levMat_one], by
    rw [levMat_mul, ← Matrix.transpose_mul]
    simp [levMat_one]⟩

theorem lev_val (A : GL (Fin n) K) : ((lev A : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) =
    levMat (A : Matrix _ _ K) ((A⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀ := rfl

/-- `Lev` is a homomorphism. -/
@[expose] noncomputable def levHom : GL (Fin n) K →* GL (Ix n) K where
  toFun := lev
  map_one' := by ext1; simp [lev_val, levMat_one]
  map_mul' A B := by
    ext1
    rw [lev_val, Units.val_mul (lev A), lev_val, lev_val, levMat_mul]
    congr 1
    simp [_root_.mul_inv_rev, Matrix.transpose_mul]

theorem lev_mem_iso (A : GL (Fin n) K) : lev A ∈ IsoGrp (StatedQuadOdd n K) := by
  rw [mem_isoGrp]
  intro v
  have h1 : ∀ i : Fin n, (Matrix.mulVec (lev A : Matrix (Ix n) (Ix n) K) v) (.inl i) =
      (Matrix.mulVec (A : Matrix (Fin n) (Fin n) K) (fun j => v (.inl j))) i := by
    intro i
    simp [lev_val, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 : ∀ i : Fin n, (Matrix.mulVec (lev A : Matrix (Ix n) (Ix n) K) v) (.inr (.inl i)) =
      (Matrix.mulVec ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ (fun j => v (.inr (.inl j)))) i := by
    intro i
    simp [lev_val, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h3 : (Matrix.mulVec (lev A : Matrix (Ix n) (Ix n) K) v) (.inr (.inr ())) =
      v (.inr (.inr ())) := by
    simp [lev_val, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  unfold StatedQuadOdd
  rw [h3]
  congr 1
  simp only [h1, h2]
  change (Matrix.mulVec (A : Matrix (Fin n) (Fin n) K) (fun j => v (.inl j))) ⬝ᵥ
      (Matrix.mulVec ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ (fun j => v (.inr (.inl j)))) =
    (fun j => v (.inl j)) ⬝ᵥ (fun j => v (.inr (.inl j)))
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  simp

end CFSG.LeanEval.Ore
