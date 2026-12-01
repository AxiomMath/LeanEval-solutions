module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-!
# Block identities for conjugating an `x · lev · z` element by an upper unipotent (piece C1)

Pure matrix algebra: `u (x L z) u⁻¹ = x₁ L₁ z₁` with `L₁ = diag(l N, D D₀)`, `D₀ = 1 - Y U`,
`N = 1 + U D₀⁻¹ Y`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]

/-- the block form `x · diag(P, Q) · z` -/
@[expose] def xLz (X P Q Y : Matrix m m K) : Matrix (m ⊕ m) (m ⊕ m) K :=
  fromBlocks 1 X 0 1 * fromBlocks P 0 0 Q * fromBlocks 1 0 Y 1

theorem xLz_eq (X P Q Y : Matrix m m K) :
    xLz X P Q Y = fromBlocks (P + X * Q * Y) (X * Q) (Q * Y) Q := by
  simp [xLz, fromBlocks_multiply]

/-- uniqueness of the block form when `Q` is invertible -/
theorem xLz_unique {X P Q Y X' P' Q' Y' : Matrix m m K} (hQ : IsUnit Q)
    (h : xLz X P Q Y = xLz X' P' Q' Y') : X = X' ∧ P = P' ∧ Q = Q' ∧ Y = Y' := by
  rw [xLz_eq, xLz_eq, fromBlocks_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h4
  have hY : Y = Y' := by
    obtain ⟨u, hu⟩ := hQ
    have := congrArg (fun M => (u⁻¹ : (Matrix m m K)ˣ).val * M) h3
    simpa [← hu, ← Matrix.mul_assoc] using this
  subst hY
  have hX : X = X' := by
    obtain ⟨u, hu⟩ := hQ
    have := congrArg (fun M => M * (u⁻¹ : (Matrix m m K)ˣ).val) h2
    simpa [← hu, Matrix.mul_assoc] using this
  subst hX
  refine ⟨rfl, ?_, rfl, rfl⟩
  simpa using h1

/-- conjugation of `x L z` by `u = [[1,U],[0,1]]` -/
theorem conjU_blk (X U l D Di Y E : Matrix m m K) (hDi : Di * D = 1) (hE : (1 - Y * U) * E = 1)
    (hE' : E * (1 - Y * U) = 1) :
    fromBlocks 1 U 0 1 * xLz X l D Y * fromBlocks 1 (-U) 0 1 =
      xLz (X + U - l * U * E * Di) (l * (1 + U * E * Y)) (D * (1 - Y * U)) (E * Y) := by
  have k1 : Y * (U * (E * Y)) = E * Y - Y := by
    have h := congrArg (fun M => M * Y) hE
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc] at h
    rw [eq_sub_iff_add_eq]
    calc Y * (U * (E * Y)) + Y = Y * (U * (E * Y)) + (E * Y - Y * (U * (E * Y))) := (by rw [h])
      _ = E * Y := by abel
  have k3 : E * (Y * U) = E - 1 := by
    have h := hE'
    simp only [Matrix.mul_sub, Matrix.mul_one] at h
    rw [eq_sub_iff_add_eq]
    calc E * (Y * U) + 1 = E * (Y * U) + (E - E * (Y * U)) := (by rw [h])
      _ = E := by abel
  have k4 : ∀ M : Matrix m m K, Di * (D * M) = M := fun M => by rw [← Matrix.mul_assoc, hDi, Matrix.one_mul]
  rw [xLz_eq, xLz_eq]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [k4, k1, k3, hDi]
  congr 1 <;> first | noncomm_ring | abel

/-- conjugation of `x L z` by `w = [[1,0],[V,1]]` -/
theorem conjW_blk (X V l D Di Y E : Matrix m m K) (hDi : Di * D = 1) (hDi' : D * Di = 1)
    (hE : (1 + V * X) * E = 1) (hE' : E * (1 + V * X) = 1) :
    fromBlocks 1 0 V 1 * xLz X l D Y * fromBlocks 1 0 (-V) 1 =
      xLz (X * E) ((1 - X * E * V) * l) ((1 + V * X) * D) (Di * (E * (V * l)) + Y - V) := by
  have kDi : ∀ N : Matrix m m K, D * (Di * N) = N := fun N => by
    rw [← Matrix.mul_assoc, hDi', Matrix.one_mul]
  have hX1 : X * E * ((1 + V * X) * D) = X * D := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc X E, hE', Matrix.mul_one]
  have e1 : (1 + V * X) * D * (Di * (E * (V * l)) + Y - V) =
      V * l + (1 + V * X) * D * Y - (1 + V * X) * D * V := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc _ D (Di * _), kDi, ← Matrix.mul_assoc,
      hE, Matrix.one_mul]
  have e2 : X * D * (Di * (E * (V * l)) + Y - V) = X * (E * (V * l)) + X * D * Y - X * D * V := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc X D (Di * _), kDi]
  rw [xLz_eq, xLz_eq, hX1, e1, Matrix.sub_mul, Matrix.one_mul]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, kDi]
  congr 1 <;> first | noncomm_ring | abel

end CFSG.LeanEval.Ore.SUn.Small2
