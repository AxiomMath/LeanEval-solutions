module

public import LeanEval.Ore.Lie.PSU.Small2.OddFullSwap1

/-!
# Full swap (odd `n`), part 2: `Wo ∈ Un`, `det Wo = 1` in characteristic `2`, and the conjugation formula
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the odd block swap as a unit -/
@[expose] def Wog (K : Type) [Field K] (m : ℕ) : GL (Fin (m + 1 + m)) K :=
  ⟨(rrO K m).symm (Wob K m), (rrO K m).symm (Wob K m),
    by rw [← map_mul, Wob_sq, map_one], by rw [← map_mul, Wob_sq, map_one]⟩

theorem Wog_inv : (Wog K m)⁻¹ = Wog K m := rfl

theorem rrO_Wog : rrO K m ((Wog K m : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)
    = Wob K m := by
  simp [Wog]

theorem Wog_mem_Un (hσ : ∀ x, σ (σ x) = x) : (Wog K m : GL (Fin (m + 1 + m)) K) ∈ Un σ (m + 1 + m) := by
  rw [memO_Un_iff, rrO_Wog, adjM_Wob hσ]
  exact Wob_conj_Jo hσ

theorem det_Wog (hc : (-1 : K) = 1) :
    ((Wog K m : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det = 1 := by
  rw [← det_rrO, rrO_Wog]
  have h := congrArg Matrix.det (Wob_sq (K := K) (m := m))
  rw [det_mul, det_one] at h
  have h2 : (2 : K) = 0 := by linear_combination (-1 : K) * hc
  have : ((Wob K m).det - 1) ^ 2 = 0 := by
    linear_combination h - ((Wob K m).det - 1) * h2
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linear_combination this

theorem Wog_mem_SUn (hσ : ∀ x, σ (σ x) = x) (hc : (-1 : K) = 1) :
    (Wog K m : GL (Fin (m + 1 + m)) K) ∈ SUn σ (m + 1 + m) :=
  ⟨Wog_mem_Un hσ, det_Wog hc⟩

theorem Wob_lam_Q (x : Matrix (Fin m) (Fin m) K) :
    Qo K (Fin m) * lamBlk m x 1 * Qo K (Fin m) = Qo K (Fin m) := by
  ext (i | i) (j | j)
  · simp [Qo, lamBlk, sc, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Qo, lamBlk, sc, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Qo, lamBlk, sc, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [Qo, lamBlk, sc, Matrix.mul_apply, Fintype.sum_sum_type]

theorem Wob_lam_QE (x : Matrix (Fin m) (Fin m) K) :
    Qo K (Fin m) * lamBlk m x 1 * Xo (1 : Matrix (Fin m) (Fin m) K) = 0 := by
  ext (i | i) j <;> simp [Qo, lamBlk, sc, Xo, Matrix.mul_apply, Fintype.sum_sum_type]

theorem Wob_lam_EtQ (x : Matrix (Fin m) (Fin m) K) :
    (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) * lamBlk m x 1 * Qo K (Fin m) = 0 := by
  ext i (j | j) <;> simp [Qo, lamBlk, sc, Matrix.mul_apply, Fintype.sum_sum_type]

theorem Wob_lam_EtE (x : Matrix (Fin m) (Fin m) K) :
    (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) * lamBlk m x 1 *
      Xo (1 : Matrix (Fin m) (Fin m) K) = x := by
  rw [lamBlk, fromCols_fB, Xo, fromCols_mul_fromRows']
  simp

theorem Wob_Y (y : Matrix (Fin m) (Fin m) K) :
    Xo (1 : Matrix (Fin m) (Fin m) K) * y * (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) =
      fromBlocks y 0 0 0 := by
  rw [Xo_mul]
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem Wob_levBlkO (hσ : ∀ x, σ (σ x) = x) (x : GL (Fin m) K) :
    Wob K m * levBlkO σ m x 1 * Wob K m = levBlkO σ m (twGL σ x) 1 := by
  set E : Matrix (Fin m ⊕ Fin 1) (Fin m) K := Xo 1 with hE
  set Et : Matrix (Fin m) (Fin m ⊕ Fin 1) K := fromCols 1 0 with hEt
  set Q : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K := Qo K (Fin m) with hQ
  set Y : Matrix (Fin m) (Fin m) K :=
    Jm K m * adjM σ ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m with hY
  set Λ : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K := lamBlk m (x : Matrix (Fin m) (Fin m) K) 1 with hΛ
  have e : Wob K m * levBlkO σ m x 1 * Wob K m =
      fromBlocks (Q * Λ * Q + E * Y * Et) (Q * Λ * E) (Et * Λ * Q) (Et * Λ * E) := by
    simp only [Wob, levBlkO, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_assoc, ← hE, ← hEt, ← hQ, ← hY, Units.val_one, ← hΛ]
  rw [e, hQ, hΛ, hE, hEt, Wob_lam_Q, Wob_lam_QE, Wob_lam_EtQ, Wob_lam_EtE, hY, Wob_Y]
  rw [levBlkO]
  congr 1
  · rw [twGL_val, lamBlk]
    ext (i | i) (j | j) <;> simp [Qo, sc, tw]
  · rw [twGL_inv_val]
    exact (tw_tw hσ _).symm

end CFSG.LeanEval.Ore.SUn.Cell
