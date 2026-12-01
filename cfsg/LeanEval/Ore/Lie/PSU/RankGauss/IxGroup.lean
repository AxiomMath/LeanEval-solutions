module

public import LeanEval.Ore.Lie.PSU.RankGauss.Ix

/-!
# SU_n rank induction: the index-type group

Adjoint and antidiagonal matrices `adjI`, `Jn` over the general index type, and the block form `adjI_blk3`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K)

/-- conjugate transpose on the three-block index type -/
@[expose] def adjI {k : ℕ} (M : Matrix (Ix k) (Ix k) K) : Matrix (Ix k) (Ix k) K := (M.map σ)ᵀ

theorem adjI_mul {k : ℕ} (A B : Matrix (Ix k) (Ix k) K) : adjI σ (A * B) = adjI σ B * adjI σ A := by
  have : (A * B).map σ = A.map σ * B.map σ := by
    ext i j; simp [Matrix.mul_apply, map_sum]
  simp [adjI, this, Matrix.transpose_mul]

theorem adjI_one {k : ℕ} : adjI σ (1 : Matrix (Ix k) (Ix k) K) = 1 := by simp [adjI]

theorem adjN_Jn {k : ℕ} : adjN σ (Jn k : Matrix (Fin k) (Fin k) K) = Jn k := by
  ext i j
  simp [adjN, Jn, Matrix.transpose_apply, add_comm i.val j.val]

theorem Jn_mul_self {k : ℕ} : (Jn k : Matrix (Fin k) (Fin k) K) * Jn k = 1 := by
  ext i j
  simp only [Jn, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hi := i.isLt
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (⟨k - 1 - i.val, by omega⟩ : Fin k)]
    · have h1 : k - 1 - i.val + i.val + 1 = k := by omega
      have h2 : i.val + (k - 1 - i.val) + 1 = k := by omega
      simp [h1, h2]
    · intro b _ hb
      have : ¬ (i.val + b.val + 1 = k) := by
        intro h; apply hb; ext; simp; omega
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro b _
      by_cases h1 : i.val + b.val + 1 = k
      · by_cases h2 : b.val + j.val + 1 = k
        · exfalso; apply hij; ext; omega
        · simp [h2]
      · simp [h1]

theorem Jn_transpose {k : ℕ} : (Jn k : Matrix (Fin k) (Fin k) K)ᵀ = Jn k := by
  ext i j; simp [Jn, Matrix.transpose_apply, add_comm i.val j.val]

theorem Jn_map {k : ℕ} : (Jn k : Matrix (Fin k) (Fin k) K).map σ = Jn k := by
  ext i j; simp only [Jn, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

/-- the form on `Ix k` -/
@[expose] def JI (k : ℕ) : Matrix (Ix k) (Ix k) K := blk3 0 0 1 0 (Jn k) 0 1 0 0

theorem adjI_blk3 {k : ℕ} (a11 : K) (a12 : Fin k → K) (a13 : K) (a21 : Fin k → K)
    (a22 : Matrix (Fin k) (Fin k) K) (a23 : Fin k → K) (a31 : K) (a32 : Fin k → K) (a33 : K) :
    adjI σ (blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33) =
      blk3 (σ a11) (fun j => σ (a21 j)) (σ a31) (fun i => σ (a12 i)) (adjN σ a22)
        (fun i => σ (a32 i)) (σ a13) (fun j => σ (a23 j)) (σ a33) := by
  ext i j
  rcases i with ⟨⟩ | ⟨a⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨b⟩ | ⟨⟩ <;>
    simp [adjI, adjN, blk3, Matrix.transpose_apply]

/-- unitary group on `Ix k` -/
@[expose] def UI (k : ℕ) : Subgroup (GL (Ix k) K) where
  carrier := {A | adjI σ (A : Matrix (Ix k) (Ix k) K) * JI k * (A : Matrix (Ix k) (Ix k) K) = JI k}
  one_mem' := by simp [adjI_one]
  mul_mem' := by
    rintro A B hA hB
    simp only [Set.mem_setOf_eq, Units.val_mul, adjI_mul]
    calc adjI σ (B : Matrix (Ix k) (Ix k) K) * adjI σ (A : Matrix (Ix k) (Ix k) K) * JI k *
        ((A : Matrix (Ix k) (Ix k) K) * (B : Matrix (Ix k) (Ix k) K))
        = adjI σ (B : Matrix (Ix k) (Ix k) K) * (adjI σ (A : Matrix (Ix k) (Ix k) K) * JI k *
          (A : Matrix (Ix k) (Ix k) K)) * (B : Matrix (Ix k) (Ix k) K) := by
          simp only [Matrix.mul_assoc]
      _ = JI k := by rw [hA, hB]
  inv_mem' := by
    rintro A hA
    have h1 : (A : Matrix (Ix k) (Ix k) K) * ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K)
        = 1 := by rw [← Units.val_mul]; simp
    have h2 : adjI σ ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) *
        adjI σ (A : Matrix (Ix k) (Ix k) K) = 1 := by
      rw [← adjI_mul, h1, adjI_one]
    show adjI σ ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) * JI k *
      ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = JI k
    calc adjI σ ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) * JI k *
        ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K)
        = adjI σ ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) *
          (adjI σ (A : Matrix (Ix k) (Ix k) K) * JI k * (A : Matrix (Ix k) (Ix k) K)) *
          ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) := by
          have hA' : adjI σ (A : Matrix (Ix k) (Ix k) K) * JI k *
            (A : Matrix (Ix k) (Ix k) K) = JI k := hA
          rw [hA']
      _ = (adjI σ ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) *
          adjI σ (A : Matrix (Ix k) (Ix k) K)) * JI k *
          ((A : Matrix (Ix k) (Ix k) K) * ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K)) := by
          simp only [Matrix.mul_assoc]
      _ = JI k := by rw [h2, h1]; simp

/-- special unitary group on `Ix k` -/
@[expose] def SUI (k : ℕ) : Subgroup (GL (Ix k) K) where
  carrier := {A | A ∈ UI σ k ∧ (A : Matrix (Ix k) (Ix k) K).det = 1}
  one_mem' := ⟨(UI σ k).one_mem, by simp⟩
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    exact ⟨(UI σ k).mul_mem hA hB, by simp [dA, dB]⟩
  inv_mem' := by
    rintro A ⟨hA, dA⟩
    refine ⟨(UI σ k).inv_mem hA, ?_⟩
    have : ((A⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K).det *
        (A : Matrix (Ix k) (Ix k) K).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rwa [dA, mul_one] at this

end CFSG.LeanEval.Ore.SUn
