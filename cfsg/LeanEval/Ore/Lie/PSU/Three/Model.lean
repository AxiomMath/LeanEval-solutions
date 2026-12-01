module

public import Mathlib

/-!
# PSU_3: the model

The adjoint `adj` for the hermitian form on `K³` and the membership predicate `mem_SU`.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K]

/-- conjugate transpose with respect to `σ` -/
@[expose] def adj (σ : K →+* K) (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  (M.map σ)ᵀ

theorem adj_mul (σ : K →+* K) (A B : Matrix (Fin 3) (Fin 3) K) :
    adj σ (A * B) = adj σ B * adj σ A := by
  have : (A * B).map σ = A.map σ * B.map σ := by
    ext i j; simp [Matrix.mul_apply, map_sum]
  simp [adj, this, Matrix.transpose_mul]

theorem adj_one (σ : K →+* K) : adj σ (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  simp [adj]

/-- The special unitary group of the form `F` (relative to `σ`). -/
@[expose] def SU (σ : K →+* K) (F : Matrix (Fin 3) (Fin 3) K) : Subgroup (GL (Fin 3) K) where
  carrier := {A | adj σ (A : Matrix (Fin 3) (Fin 3) K) * F * (A : Matrix (Fin 3) (Fin 3) K) = F ∧
    (A : Matrix (Fin 3) (Fin 3) K).det = 1}
  one_mem' := by simp [adj_one]
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    refine ⟨?_, by simp [dA, dB]⟩
    simp only [Units.val_mul, adj_mul]
    calc adj σ (B : Matrix (Fin 3) (Fin 3) K) * adj σ (A : Matrix (Fin 3) (Fin 3) K) * F *
        ((A : Matrix (Fin 3) (Fin 3) K) * (B : Matrix (Fin 3) (Fin 3) K))
        = adj σ (B : Matrix (Fin 3) (Fin 3) K) * (adj σ (A : Matrix (Fin 3) (Fin 3) K) * F *
          (A : Matrix (Fin 3) (Fin 3) K)) * (B : Matrix (Fin 3) (Fin 3) K) := by
          simp only [Matrix.mul_assoc]
      _ = F := by rw [hA, hB]
  inv_mem' := by
    rintro A ⟨hA, dA⟩
    refine ⟨?_, ?_⟩
    · have h1 : (A : Matrix (Fin 3) (Fin 3) K) * ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
          = 1 := by rw [← Units.val_mul]; simp
      have h2 : adj σ ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
          adj σ (A : Matrix (Fin 3) (Fin 3) K) = 1 := by
        rw [← adj_mul, h1, adj_one]
      calc adj σ ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * F *
          ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
          = adj σ ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
            (adj σ (A : Matrix (Fin 3) (Fin 3) K) * F * (A : Matrix (Fin 3) (Fin 3) K)) *
            ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by rw [hA]
        _ = (adj σ ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
            adj σ (A : Matrix (Fin 3) (Fin 3) K)) * F *
            ((A : Matrix (Fin 3) (Fin 3) K) * ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K))
              := by simp only [Matrix.mul_assoc]
        _ = F := by rw [h2, h1]; simp
    · have : ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det *
          (A : Matrix (Fin 3) (Fin 3) K).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul]; simp
      rwa [dA, mul_one] at this

theorem mem_SU {σ : K →+* K} {F : Matrix (Fin 3) (Fin 3) K} {A : GL (Fin 3) K} :
    A ∈ SU σ F ↔ adj σ (A : Matrix (Fin 3) (Fin 3) K) * F * (A : Matrix (Fin 3) (Fin 3) K) = F ∧
      (A : Matrix (Fin 3) (Fin 3) K).det = 1 := Iff.rfl

end CFSG.LeanEval.Ore.SU3
