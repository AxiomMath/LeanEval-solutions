module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFlip

/-!
# SU₆ Siegel cover: Hermitian Siegel subgroups and Levi conjugation
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

theorem upperG_mul (S T : Matrix (Fin 3) (Fin 3) K) : upperG S * upperG T = upperG (S + T) := by
  apply Units.ext
  rw [Units.val_mul, upperG_coe, upperG_coe, upperG_coe, blocks6_mul]
  congr 1 <;> simp [Matrix.mul_add, add_comm]

theorem lowerG_mul (S T : Matrix (Fin 3) (Fin 3) K) : lowerG S * lowerG T = lowerG (S + T) := by
  apply Units.ext
  rw [Units.val_mul, lowerG_coe, lowerG_coe, lowerG_coe, blocks6_mul]
  congr 1 <;> simp [Matrix.mul_add, add_comm]

theorem upperG_zero : upperG (0 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  apply Units.ext
  rw [upperG_coe, Units.val_one, ← blocks6_one]; simp

theorem lowerG_zero : lowerG (0 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  apply Units.ext
  rw [lowerG_coe, Units.val_one, ← blocks6_one]; simp

theorem upperG_inj {S T : Matrix (Fin 3) (Fin 3) K} (h : upperG S = upperG T) : S = T := by
  have := congrArg (fun g : GL (Fin 6) K => blkB (g : Matrix (Fin 6) (Fin 6) K)) h
  simp only [upperG_coe, blkB_blocks6] at this
  have h2 := congrArg (fun X => J3 * X) this
  simpa [J3_mul_J3_mul] using h2

theorem lowerG_inj {S T : Matrix (Fin 3) (Fin 3) K} (h : lowerG S = lowerG T) : S = T := by
  have := congrArg (fun g : GL (Fin 6) K => blkC (g : Matrix (Fin 6) (Fin 6) K)) h
  simp only [lowerG_coe, blkC_blocks6] at this
  have h2 := congrArg (fun X => J3 * X) this
  simpa [J3_mul_J3_mul] using h2

/-- The Hermitian upper Siegel subgroup. -/
@[expose] def UpS : Subgroup (GL (Fin 6) K) where
  carrier := {g | ∃ S, HermM σ S ∧ g = upperG S}
  one_mem' := ⟨0, by simp [HermM, adjN_zero], upperG_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact ⟨S + T, by unfold HermM at *; rw [adjN_add, hS, hT], (upperG_mul S T).symm ▸ rfl⟩
  inv_mem' := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, hS, upperG_inv S⟩

/-- The Hermitian lower Siegel subgroup. -/
@[expose] def LoS : Subgroup (GL (Fin 6) K) where
  carrier := {g | ∃ S, HermM σ S ∧ g = lowerG S}
  one_mem' := ⟨0, by simp [HermM, adjN_zero], lowerG_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact ⟨S + T, by unfold HermM at *; rw [adjN_add, hS, hT], (lowerG_mul S T).symm ▸ rfl⟩
  inv_mem' := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, hS, lowerG_inv S⟩

theorem UpS_le_SUn : UpS σ ≤ SUn σ 6 := by
  rintro _ ⟨S, hS, rfl⟩; exact upperG_mem_SUn σ hS

theorem LoS_le_SUn : LoS σ ≤ SUn σ 6 := by
  rintro _ ⟨S, hS, rfl⟩; exact lowerG_mem_SUn σ hS

theorem upperG_mem_UpS {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : upperG S ∈ UpS σ := ⟨S, hS, rfl⟩
theorem lowerG_mem_LoS {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S) : lowerG S ∈ LoS σ := ⟨S, hS, rfl⟩

theorem coe_gl_mul_inv (M : GL (Fin 3) K) :
    (M : Matrix (Fin 3) (Fin 3) K) * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
  rw [← Units.val_mul]; simp

theorem coe_gl_inv_mul (M : GL (Fin 3) K) :
    ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (M : Matrix (Fin 3) (Fin 3) K) = 1 := by
  rw [← Units.val_mul]; simp

theorem J3_sandwich (X Y : Matrix (Fin 3) (Fin 3) K) :
    J3 * X * J3 * (J3 * Y * J3) = J3 * (X * Y) * J3 := by
  calc J3 * X * J3 * (J3 * Y * J3) = J3 * X * (J3 * J3) * Y * J3 := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [J3_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem levG_one : levG σ (1 : GL (Fin 3) K) = 1 := by
  apply Units.ext
  rw [levG_coe]
  simp only [inv_one, Units.val_one, adjN_one, Matrix.mul_one, J3_mul_self]
  exact blocks6_one

theorem levG_mul (M N : GL (Fin 3) K) : levG σ (M * N) = levG σ M * levG σ N := by
  apply Units.ext
  rw [Units.val_mul, levG_coe, levG_coe, levG_coe, blocks6_mul]
  congr 1
  · simp
  · simp
  · simp
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, _root_.mul_inv_rev, Units.val_mul, adjN_mul]
    rw [J3_sandwich]

theorem levG_inv (M : GL (Fin 3) K) : (levG σ M)⁻¹ = levG σ M⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← levG_mul, mul_inv_cancel, levG_one])

variable {σ}

/-- Hermitian-ness of the conjugated upper parameter. -/
theorem herm_conj (hσσ : ∀ x, σ (σ x) = x) (N : Matrix (Fin 3) (Fin 3) K) {S : Matrix (Fin 3) (Fin 3) K}
    (hS : HermM σ S) : HermM σ (N * S * adjN σ N) := by
  unfold HermM at *
  rw [adjN_mul, adjN_mul, adjN_adjN σ hσσ, hS, Matrix.mul_assoc]

theorem levG_conj_upper (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) (S : Matrix (Fin 3) (Fin 3) K) :
    levG σ M * upperG S * (levG σ M)⁻¹ =
      upperG ((J3 * (M : Matrix (Fin 3) (Fin 3) K) * J3) * S *
        adjN σ (J3 * (M : Matrix (Fin 3) (Fin 3) K) * J3)) := by
  rw [levG_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, levG_coe, levG_coe, upperG_coe, upperG_coe, blocks6_mul, blocks6_mul]
  simp only [inv_inv]
  congr 1
  · simp [coe_gl_mul_inv]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.one_mul, zero_add]
    rw [adjN_mul, adjN_mul, adjN_J3]
    simp only [Matrix.mul_assoc, J3_mul_J3_mul]
  · simp
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      inv_inv]
    rw [J3_sandwich, ← adjN_mul, coe_gl_mul_inv, adjN_one]
    simp [J3_mul_self]

theorem levG_conj_lower (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) (S : Matrix (Fin 3) (Fin 3) K) :
    levG σ M * lowerG S * (levG σ M)⁻¹ =
      lowerG (adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * S *
        ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) := by
  rw [levG_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, levG_coe, levG_coe, lowerG_coe, lowerG_coe, blocks6_mul, blocks6_mul]
  simp only [inv_inv]
  congr 1
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    exact coe_gl_mul_inv M
  · simp
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc, J3_mul_J3_mul]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    rw [J3_sandwich, ← adjN_mul, coe_gl_mul_inv, adjN_one]
    simp [J3_mul_self]

theorem herm_conj_lower (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) {S : Matrix (Fin 3) (Fin 3) K}
    (hS : HermM σ S) : HermM σ (adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * S *
        ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) := by
  have := herm_conj hσσ (adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) hS
  rwa [adjN_adjN σ hσσ] at this

theorem levG_conj_UpS (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) {y : GL (Fin 6) K}
    (hy : y ∈ UpS σ) : levG σ M * y * (levG σ M)⁻¹ ∈ UpS σ := by
  obtain ⟨S, hS, rfl⟩ := hy
  rw [levG_conj_upper hσσ]
  exact ⟨_, herm_conj hσσ _ hS, rfl⟩

theorem levG_conj_LoS (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) {y : GL (Fin 6) K}
    (hy : y ∈ LoS σ) : levG σ M * y * (levG σ M)⁻¹ ∈ LoS σ := by
  obtain ⟨S, hS, rfl⟩ := hy
  rw [levG_conj_lower hσσ]
  exact ⟨_, herm_conj_lower hσσ M hS, rfl⟩

theorem levG_mem_normalizer_UpS (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) :
    levG σ M ∈ Subgroup.normalizer ((UpS σ : Subgroup (GL (Fin 6) K)) : Set (GL (Fin 6) K)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨levG_conj_UpS hσσ M, fun hh => ?_⟩
  have := levG_conj_UpS hσσ M⁻¹ hh
  rwa [← levG_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this

theorem levG_mem_normalizer_LoS (hσσ : ∀ x, σ (σ x) = x) (M : GL (Fin 3) K) :
    levG σ M ∈ Subgroup.normalizer ((LoS σ : Subgroup (GL (Fin 6) K)) : Set (GL (Fin 6) K)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨levG_conj_LoS hσσ M, fun hh => ?_⟩
  have := levG_conj_LoS hσσ M⁻¹ hh
  rwa [← levG_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this

end CFSG.LeanEval.Ore.SUn
