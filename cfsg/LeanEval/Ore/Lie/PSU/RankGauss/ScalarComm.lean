module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# Scalar commutators in `U_k`, given an orthonormal basis

If `P^* J_k P = 1` and `μ σ μ = 1`, `μ ^ k = 1`, then `μ • 1` is a commutator in `Un σ k`:
in the orthonormal basis, `a` is the cyclic shift and `b = diag(μ ^ i)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- Standard unitary matrices conjugate into `Un` given an orthonormal basis. -/
theorem conj_mem_Un {σ : K →+* K} {k : ℕ} (P : GL (Fin k) K)
    (hP : adjN σ (P : Matrix (Fin k) (Fin k) K) * Jn k * (P : Matrix (Fin k) (Fin k) K) = 1)
    {h : GL (Fin k) K}
    (hh : adjN σ (h : Matrix (Fin k) (Fin k) K) * (h : Matrix (Fin k) (Fin k) K) = 1) :
    P * h * P⁻¹ ∈ Un σ k := by
  have hPinv : (P : Matrix (Fin k) (Fin k) K) * ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
      = 1 := by rw [← Units.val_mul]; simp
  have hJ : Jn k = adjN σ ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
      ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) := by
    have h2 : adjN σ ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
        adjN σ (P : Matrix (Fin k) (Fin k) K) = 1 := by
      rw [← adjN_mul, hPinv, adjN_one]
    calc Jn k = (adjN σ ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
        adjN σ (P : Matrix (Fin k) (Fin k) K)) * Jn k *
        ((P : Matrix (Fin k) (Fin k) K) * ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)) := by
          rw [h2, hPinv]; simp
      _ = adjN σ ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
          (adjN σ (P : Matrix (Fin k) (Fin k) K) * Jn k * (P : Matrix (Fin k) (Fin k) K)) *
          ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP]; simp
  show adjN σ ((P * h * P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) * Jn k *
    ((P * h * P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = Jn k
  simp only [Units.val_mul, adjN_mul]
  set Q := ((P⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
  set P' := (P : Matrix (Fin k) (Fin k) K)
  set H := (h : Matrix (Fin k) (Fin k) K)
  calc adjN σ Q * (adjN σ H * adjN σ P') * Jn k * (P' * H * Q)
      = adjN σ Q * adjN σ H * (adjN σ P' * Jn k * P') * H * Q := by
        simp only [Matrix.mul_assoc]
    _ = adjN σ Q * (adjN σ H * H) * Q := by rw [hP]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = Jn k := by rw [hh, hJ]; simp

/-- the cyclic shift permutation matrix -/
def shiftM (K : Type) [Field K] (k : ℕ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if finRotate k i = j then 1 else 0

theorem shiftM_mul_transpose (k : ℕ) : shiftM K k * (shiftM K k)ᵀ = 1 := by
  ext i j
  simp [shiftM, Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply]

theorem shiftM_transpose_mul (k : ℕ) : (shiftM K k)ᵀ * shiftM K k = 1 :=
  mul_eq_one_comm.mp (shiftM_mul_transpose k)

theorem shiftM_diag (k : ℕ) (d : Fin k → K) :
    shiftM K k * Matrix.diagonal d * (shiftM K k)ᵀ = Matrix.diagonal (fun i => d (finRotate k i)) := by
  ext i j
  simp [shiftM, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  by_cases h : i = j <;> simp [h]

/-- In an orthonormal basis the cyclic shift and `diag(μ ^ i)` commute up to `μ`. -/
theorem scalar_comm_of_basis {σ : K →+* K} {k : ℕ} (P : GL (Fin k) K)
    (hP : adjN σ (P : Matrix (Fin k) (Fin k) K) * Jn k * (P : Matrix (Fin k) (Fin k) K) = 1)
    (hk : 1 ≤ k) (μ : K) (h1 : μ * σ μ = 1) (hμ : μ ^ k = 1) :
    ∃ a ∈ Un σ k, ∃ b ∈ Un σ k,
      ((a * b * a⁻¹ * b⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
        μ • (1 : Matrix (Fin k) (Fin k) K) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set A := shiftM K (n + 1) with hA
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.diagonal (fun i => μ ^ i.val) with hB
  set B' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.diagonal (fun i => σ μ ^ i.val) with hB'
  have hBB' : B * B' = 1 := by
    rw [hB, hB', Matrix.diagonal_mul_diagonal]
    have : (fun i : Fin (n + 1) => μ ^ i.val * σ μ ^ i.val) = fun _ => 1 := by
      funext i; rw [← mul_pow, h1, one_pow]
    rw [this]; exact Matrix.diagonal_one
  have hB'B : B' * B = 1 := mul_eq_one_comm.mp hBB'
  let a : GL (Fin (n + 1)) K := ⟨A, Aᵀ, shiftM_mul_transpose _, shiftM_transpose_mul _⟩
  let b : GL (Fin (n + 1)) K := ⟨B, B', hBB', hB'B⟩
  have hadjA : adjN σ A = Aᵀ := by
    ext i j
    simp only [adjN, hA, shiftM, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
    by_cases h : finRotate (n + 1) j = i <;> simp [h]
  have hadjB : adjN σ B = B' := by
    ext i j
    simp only [adjN, hB, hB', Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hcomm : ((a * b * a⁻¹ * b⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
    show A * B * Aᵀ * B' = _
    have e : A * B * Aᵀ = Matrix.diagonal (fun i => μ ^ (finRotate (n + 1) i).val) :=
      shiftM_diag (n + 1) (fun i => μ ^ i.val)
    rw [e, hB', Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    have hσ : ∀ m : ℕ, σ μ ^ m * μ ^ m = 1 := fun m => by
      rw [← mul_pow, mul_comm, h1, one_pow]
    rw [coe_finRotate]
    split_ifs with h
    · have hi : i.val = n := by rw [h]; rfl
      rw [hi]
      have : μ * μ ^ n = 1 := by rw [← pow_succ']; exact hμ
      calc μ ^ 0 * σ μ ^ n = μ * (μ ^ n * σ μ ^ n) := by
            rw [pow_zero, ← mul_assoc, this]
        _ = μ := by rw [mul_comm (μ ^ n), hσ, mul_one]
    · calc μ ^ (i.val + 1) * σ μ ^ i.val = μ * (σ μ ^ i.val * μ ^ i.val) := by ring
        _ = μ := by rw [hσ, mul_one]
  refine ⟨P * a * P⁻¹, conj_mem_Un P hP ?_, P * b * P⁻¹, conj_mem_Un P hP ?_, ?_⟩
  · show adjN σ A * A = 1
    rw [hadjA]; exact shiftM_transpose_mul _
  · show adjN σ B * B = 1
    rw [hadjB]; exact hB'B
  · have : P * a * P⁻¹ * (P * b * P⁻¹) * (P * a * P⁻¹)⁻¹ * (P * b * P⁻¹)⁻¹ =
        P * (a * b * a⁻¹ * b⁻¹) * P⁻¹ := by group
    rw [this, Units.val_mul, Units.val_mul, hcomm]
    have hPinv : (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
        ((P⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := by
      rw [← Units.val_mul]; simp
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPinv]

end CFSG.LeanEval.Ore.SUn
