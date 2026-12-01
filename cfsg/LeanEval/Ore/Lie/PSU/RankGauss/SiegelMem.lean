module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelObj

/-!
# SU₆ Siegel cell: `upperG`, `lowerG`, `levG` are unitary (S1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

theorem mem_Un_iff {A : GL (Fin 6) K} :
    A ∈ Un σ 6 ↔ adjN σ (A : Matrix (Fin 6) (Fin 6) K) * Jn 6 * (A : Matrix (Fin 6) (Fin 6) K) = Jn 6 :=
  Iff.rfl

theorem J3_mul_J3_mul (S : Matrix (Fin 3) (Fin 3) K) : J3 * (J3 * S) = S := by
  rw [← Matrix.mul_assoc, J3_mul_self, Matrix.one_mul]

theorem mul_J3_mul_J3 (S : Matrix (Fin 3) (Fin 3) K) : S * J3 * J3 = S := by
  rw [Matrix.mul_assoc, J3_mul_self, Matrix.mul_one]

theorem upperG_mem_Un {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : upperG S ∈ Un σ 6 := by
  rw [mem_Un_iff, upperG_coe, adjN_blocks6, Jn6_eq, adjN_one, adjN_zero, adjN_mul, hS, adjN_J3,
    blocks6_mul, blocks6_mul]
  congr 1 <;> simp [J3_mul_J3_mul, mul_J3_mul_J3, mat_add_self]

theorem lowerG_mem_Un {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : lowerG S ∈ Un σ 6 := by
  rw [mem_Un_iff, lowerG_coe, adjN_blocks6, Jn6_eq, adjN_one, adjN_zero, adjN_mul, hS, adjN_J3,
    blocks6_mul, blocks6_mul]
  congr 1 <;> simp [J3_mul_J3_mul, mul_J3_mul_J3, mat_add_self]

theorem levG_mem_Un (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) : levG σ M ∈ Un σ 6 := by
  rw [mem_Un_iff, levG_coe, adjN_blocks6, Jn6_eq, adjN_zero]
  have h1 : ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (M : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h2 : (M : Matrix (Fin 3) (Fin 3) K) * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [blocks6_mul, blocks6_mul]
  have hD : adjN σ (J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3) =
      J3 * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3 := by
    rw [adjN_mul, adjN_mul, adjN_J3, adjN_adjN σ hσσ]
    simp only [Matrix.mul_assoc]
  have eA : adjN σ (M : Matrix (Fin 3) (Fin 3) K) * J3 * (J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3) = J3 := by
    calc _ = adjN σ (M : Matrix (Fin 3) (Fin 3) K) * (J3 * J3) *
          adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3 := by simp only [Matrix.mul_assoc]
      _ = J3 := by
        rw [J3_mul_self, Matrix.mul_one, ← adjN_mul, h1, adjN_one, Matrix.one_mul]
  have eB : J3 * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3 * J3 * (M : Matrix (Fin 3) (Fin 3) K) = J3 := by
    rw [Matrix.mul_assoc _ J3 J3, J3_mul_self, Matrix.mul_one, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hD]
  congr 1 <;> simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, eA, eB]

theorem blocks6_det_upper (A B D : Matrix (Fin 3) (Fin 3) K) :
    (blocks6 A B 0 D).det = A.det * D.det := by
  unfold blocks6
  rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

theorem blocks6_det_lower (A C D : Matrix (Fin 3) (Fin 3) K) :
    (blocks6 A 0 C D).det = A.det * D.det := by
  unfold blocks6
  rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

theorem J3_det_sq : (J3 : Matrix (Fin 3) (Fin 3) K).det * (J3 : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  rw [← Matrix.det_mul, J3_mul_self, Matrix.det_one]

theorem det_J3_conj (X : Matrix (Fin 3) (Fin 3) K) : (J3 * X * J3).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have := J3_det_sq (K := K)
  calc _ = X.det * ((J3 : Matrix (Fin 3) (Fin 3) K).det * (J3 : Matrix (Fin 3) (Fin 3) K).det) := by ring
    _ = X.det := by rw [this, mul_one]

theorem det_adjN (σ : K →+* K) (X : Matrix (Fin 3) (Fin 3) K) : (adjN σ X).det = σ X.det := by
  rw [adjN, Matrix.det_transpose]
  exact (RingHom.map_det σ X).symm

theorem upperG_det (S : Matrix (Fin 3) (Fin 3) K) :
    ((upperG S : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K).det = 1 := by
  rw [upperG_coe, blocks6_det_upper]; simp

theorem lowerG_det (S : Matrix (Fin 3) (Fin 3) K) :
    ((lowerG S : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K).det = 1 := by
  rw [lowerG_coe, blocks6_det_lower]; simp

theorem levG_det (M : GL (Fin 3) K) :
    ((levG σ M : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K).det =
      (M : Matrix (Fin 3) (Fin 3) K).det * (σ (M : Matrix (Fin 3) (Fin 3) K).det)⁻¹ := by
  rw [levG_coe, blocks6_det_upper, det_J3_conj, det_adjN]
  congr 2
  have : ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det * (M : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, this, map_one])

theorem upperG_mem_SUn {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : upperG S ∈ SUn σ 6 :=
  ⟨upperG_mem_Un σ hS, upperG_det S⟩

theorem lowerG_mem_SUn {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : lowerG S ∈ SUn σ 6 :=
  ⟨lowerG_mem_Un σ hS, lowerG_det S⟩

theorem levG_mem_SUn_iff (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) :
    levG σ M ∈ SUn σ 6 ↔ σ (M : Matrix (Fin 3) (Fin 3) K).det = (M : Matrix (Fin 3) (Fin 3) K).det := by
  have hu : (M : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
    have := M.det.ne_zero
    simpa using this
  have hsu : σ (M : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by simpa using hu
  constructor
  · rintro ⟨-, h⟩
    rw [levG_det] at h
    field_simp at h
    exact h.symm
  · intro h
    refine ⟨levG_mem_Un σ hσσ M, ?_⟩
    rw [levG_det, h]
    field_simp

end CFSG.LeanEval.Ore.SUn
