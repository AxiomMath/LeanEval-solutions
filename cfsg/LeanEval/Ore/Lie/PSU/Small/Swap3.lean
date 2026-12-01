module

public import LeanEval.Ore.Lie.PSU.Small.Swap2
public import LeanEval.Ore.Lie.PSU.Small.Bad2

/-!
# Bridge: the `P₀`-form of the swap data gives the entrywise hypotheses of `swap_conj_levBlk`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the coordinate projection `E_{e0 e0}` -/
@[expose] def P0 (K : Type) [Field K] (e0 : Fin m) : Matrix (Fin m) (Fin m) K :=
  Matrix.vecMulVec (Pi.single e0 (1 : K)) (Pi.single e0 (1 : K))

theorem P0_apply (e0 i j : Fin m) :
    P0 K e0 i j = if i = e0 ∧ j = e0 then 1 else 0 := by
  by_cases hi : i = e0 <;> by_cases hj : j = e0 <;> simp [P0, Matrix.vecMulVec_apply, Pi.single_apply, hi, hj]

theorem P0_mul_P0 (e0 : Fin m) : P0 K e0 * P0 K e0 = P0 K e0 := by
  rw [P0, vmv_mul]; simp

theorem mul_P0_apply (e0 : Fin m) (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (X * P0 K e0) i j = if j = e0 then X i e0 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single e0]
  · rw [P0_apply]; by_cases hj : j = e0 <;> simp [hj]
  · intro k _ hk; rw [P0_apply]; simp [hk]
  · simp

theorem P0_mul_apply (e0 : Fin m) (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (P0 K e0 * X) i j = if i = e0 then X e0 j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single e0]
  · rw [P0_apply]; by_cases hi : i = e0 <;> simp [hi]
  · intro k _ hk; rw [P0_apply]; simp [hk]
  · simp

theorem swap_conj_levBlk_P0 (hσσ : ∀ x, σ (σ x) = x) (e0 : Fin m) (D1 D2 : GL (Fin m) K) (mu : K)
    (hmu : mu ≠ 0)
    (h1 : (D1 : Matrix (Fin m) (Fin m) K) * P0 K e0 = mu⁻¹ • P0 K e0)
    (h1' : P0 K e0 * (D1 : Matrix (Fin m) (Fin m) K) = mu⁻¹ • P0 K e0)
    (hD21 : (D2 : Matrix (Fin m) (Fin m) K) = D1 + (σ mu - mu⁻¹) • P0 K e0) :
    Sb K e0 * levBlk σ m D1 * Sb K e0 = levBlk σ m D2 := by
  have hsmu : σ mu ≠ 0 := by rw [map_ne_zero]; exact hmu
  set C1 : Matrix (Fin m) (Fin m) K := ((D1⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) with hC1
  have hCD : C1 * (D1 : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [hC1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hDC : (D1 : Matrix (Fin m) (Fin m) K) * C1 = 1 := by
    rw [hC1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hCP : C1 * P0 K e0 = mu • P0 K e0 := by
    have e : mu⁻¹ • (C1 * P0 K e0) = P0 K e0 := by
      rw [← Matrix.mul_smul, ← h1, ← Matrix.mul_assoc, hCD, Matrix.one_mul]
    calc C1 * P0 K e0 = mu • (mu⁻¹ • (C1 * P0 K e0)) := by
          rw [smul_smul, mul_inv_cancel₀ hmu, one_smul]
      _ = mu • P0 K e0 := by rw [e]
  have hPC : P0 K e0 * C1 = mu • P0 K e0 := by
    have e : mu⁻¹ • (P0 K e0 * C1) = P0 K e0 := by
      rw [← Matrix.smul_mul, ← h1', Matrix.mul_assoc, hDC, Matrix.mul_one]
    calc P0 K e0 * C1 = mu • (mu⁻¹ • (P0 K e0 * C1)) := by
          rw [smul_smul, mul_inv_cancel₀ hmu, one_smul]
      _ = mu • P0 K e0 := by rw [e]
  -- inverse of D2
  have hC2 : ((D2⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      C1 + ((σ mu)⁻¹ - mu) • P0 K e0 := by
    rw [Matrix.coe_units_inv]
    apply Matrix.inv_eq_left_inv
    have key : (σ mu - mu⁻¹) * mu + ((σ mu)⁻¹ - mu) * mu⁻¹ + ((σ mu)⁻¹ - mu) * (σ mu - mu⁻¹) = 0 := by
      field_simp; ring
    calc (C1 + ((σ mu)⁻¹ - mu) • P0 K e0) * (D2 : Matrix (Fin m) (Fin m) K)
        = 1 + ((σ mu - mu⁻¹) * mu + ((σ mu)⁻¹ - mu) * mu⁻¹ +
            ((σ mu)⁻¹ - mu) * (σ mu - mu⁻¹)) • P0 K e0 := by
          rw [hD21]
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hCD, hCP, h1', P0_mul_P0,
            smul_smul]
          module
      _ = 1 := by rw [key, zero_smul, add_zero]
  have eA1 : ∀ j, j ≠ e0 →
      (D1 : Matrix (Fin m) (Fin m) K) e0 j = 0 ∧ (D1 : Matrix (Fin m) (Fin m) K) j e0 = 0 := by
    intro j hj
    constructor
    · have := congrFun (congrFun h1' e0) j
      rw [P0_mul_apply] at this
      simpa [Matrix.smul_apply, P0_apply, hj.symm, hj] using this
    · have := congrFun (congrFun h1 j) e0
      rw [mul_P0_apply] at this
      simpa [Matrix.smul_apply, P0_apply, hj] using this
  have eD11 : (D1 : Matrix (Fin m) (Fin m) K) e0 e0 = mu⁻¹ := by
    have := congrFun (congrFun h1' e0) e0
    rw [P0_mul_apply] at this
    simpa [Matrix.smul_apply, P0_apply] using this
  have eC11 : C1 e0 e0 = mu := by
    have := congrFun (congrFun hPC e0) e0
    rw [P0_mul_apply] at this
    simpa [Matrix.smul_apply, P0_apply] using this
  have eC1 : ∀ j, j ≠ e0 → C1 e0 j = 0 ∧ C1 j e0 = 0 := by
    intro j hj
    constructor
    · have := congrFun (congrFun hPC e0) j
      rw [P0_mul_apply] at this
      simpa [Matrix.smul_apply, P0_apply, hj.symm, hj] using this
    · have := congrFun (congrFun hCP j) e0
      rw [mul_P0_apply] at this
      simpa [Matrix.smul_apply, P0_apply, hj] using this
  have eD2 : ∀ i j, ¬ (i = e0 ∧ j = e0) →
      (D2 : Matrix (Fin m) (Fin m) K) i j = (D1 : Matrix (Fin m) (Fin m) K) i j := by
    intro i j h
    rw [hD21, Matrix.add_apply, Matrix.smul_apply, P0_apply, if_neg h]; simp
  have eC2 : ∀ i j, ¬ (i = e0 ∧ j = e0) →
      ((D2⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = C1 i j := by
    intro i j h
    rw [hC2, Matrix.add_apply, Matrix.smul_apply, P0_apply, if_neg h]; simp
  refine swap_conj_levBlk hσσ e0 D1 D2 eA1 eC1 eD2 eC2 ?_ ?_
  · rw [hD21, Matrix.add_apply, Matrix.smul_apply, P0_apply, if_pos ⟨rfl, rfl⟩, ← hC1, eC11, eD11]
    simp
  · rw [hC2, Matrix.add_apply, Matrix.smul_apply, P0_apply, if_pos ⟨rfl, rfl⟩, eC11, eD11,
      map_inv₀]
    simp

end CFSG.LeanEval.Ore.SUn.Cell
