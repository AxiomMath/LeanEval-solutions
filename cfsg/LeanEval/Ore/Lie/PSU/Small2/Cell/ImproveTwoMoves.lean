module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.ImproveTwoAux

/-!
# The `radU` and `radV` perturbations for `q = 2` (piece C1c)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

section
variable (hσ : ∀ x, σ (σ x) = x) (h2 : (2 : K) = 0) (hfix : ∀ x, σ x = x → x = 0 ∨ x = 1)
  (hm : 2 ≤ m)

include hσ h2 hfix hm

theorem exists_U_good {Y : Matrix (Fin m) (Fin m) K}
    (hYs : Jm K m * Y + adjM σ Y * Jm K m = 0) (hY0 : Y ≠ 0) :
    ∃ U E : Matrix (Fin m) (Fin m) K, Jm K m * U + adjM σ U * Jm K m = 0 ∧
      (1 - Y * U) * E = 1 ∧ E * (1 - Y * U) = 1 ∧ ∀ b : K, 1 + U * E * Y ≠ b • 1 := by
  have hJJ := Jm_mul_Jm (K := K) m
  have hJa : adjM σ (Jm K m : Matrix (Fin m) (Fin m) K) = Jm K m := adjM_Jm m
  have h2' : ∀ A : Matrix (Fin m) (Fin m) K, A + A = 0 := fun A => by
    rw [← two_smul K A, h2, zero_smul]
  have hJY : adjM σ Y * Jm K m = Jm K m * Y := by
    have := eq_neg_of_add_eq_zero_right hYs
    rw [this, neg_eq_of_add_eq_zero_right (h2' _)]
  have hadj : adjM σ Y = Jm K m * Y * Jm K m := by
    calc adjM σ Y = adjM σ Y * (Jm K m * Jm K m) := by rw [hJJ, Matrix.mul_one]
      _ = (adjM σ Y * Jm K m) * Jm K m := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hJY]
  set J : Matrix (Fin m) (Fin m) K := Jm K m
  set T := Y * J with hT
  have hTh : adjM σ T = T := by
    rw [hT, adjM_mul, hJa, hadj]
    calc J * (J * Y * J) = (J * J) * Y * J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJJ, Matrix.one_mul]
  have hT0 : T ≠ 0 := by
    intro h
    apply hY0
    calc Y = Y * (J * J) := by rw [hJJ, Matrix.mul_one]
      _ = T * J := by rw [hT, Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.zero_mul]
  obtain ⟨R, hRh, hRd, hRn⟩ := herm_core hσ h2 hfix hm hTh hT0
  have hYT : Y = T * J := by
    calc Y = Y * (J * J) := by rw [hJJ, Matrix.mul_one]
      _ = T * J := by rw [hT, Matrix.mul_assoc]
  have hYU : Y * (J * R) = T * R := by rw [hT, Matrix.mul_assoc]
  have hdet : (1 + T * R).det ≠ 0 := by
    rw [Matrix.det_one_add_mul_comm]; exact hRd
  obtain ⟨E, hE1, hE2⟩ := exists_inv_one_add (T * R) hdet
  have hsub : 1 - Y * (J * R) = 1 + T * R := by rw [char2_sub h2, hYU]
  refine ⟨J * R, E, ?_, by rw [hsub]; exact hE1, by rw [hsub]; exact hE2, ?_⟩
  · rw [adjM_mul, hRh, hJa]
    calc J * (J * R) + R * J * J = (J * J) * R + R * (J * J) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hJJ, Matrix.one_mul, Matrix.mul_one]; exact h2' R
  · intro b hb
    obtain ⟨d, hd⟩ := scalar_of_inv h2 (by omega) (P := Y) (Q := J * R) (E := E)
      (by rw [hYU]; exact hE1) hb
    apply hRn d
    have h3 : J * (R * T) * J = d • (1 : Matrix (Fin m) (Fin m) K) := by
      rw [← hd, hYT]; simp only [Matrix.mul_assoc]
    calc R * T = (J * J) * (R * T) * (J * J) := by rw [hJJ, Matrix.one_mul, Matrix.mul_one]
      _ = J * (J * (R * T) * J) * J := by simp only [Matrix.mul_assoc]
      _ = d • (1 : Matrix (Fin m) (Fin m) K) := by
        rw [h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJJ]

theorem exists_V_good {X : Matrix (Fin m) (Fin m) K}
    (hXs : Jm K m * X + adjM σ X * Jm K m = 0) (hX0 : X ≠ 0) :
    ∃ V E : Matrix (Fin m) (Fin m) K, Jm K m * V + adjM σ V * Jm K m = 0 ∧
      (1 + V * X) * E = 1 ∧ E * (1 + V * X) = 1 ∧ ∀ b : K, 1 - X * E * V ≠ b • 1 := by
  have hJJ := Jm_mul_Jm (K := K) m
  have hJa : adjM σ (Jm K m : Matrix (Fin m) (Fin m) K) = Jm K m := adjM_Jm m
  have h2' : ∀ A : Matrix (Fin m) (Fin m) K, A + A = 0 := fun A => by
    rw [← two_smul K A, h2, zero_smul]
  set J : Matrix (Fin m) (Fin m) K := Jm K m
  set T := J * X with hT
  have hXJ : adjM σ X * J = J * X := by
    have := eq_neg_of_add_eq_zero_right hXs
    rw [this, neg_eq_of_add_eq_zero_right (h2' _)]
  have hTh : adjM σ T = T := by rw [hT, adjM_mul, hJa, hXJ]
  have hXT : X = J * T := by rw [hT, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hT0 : T ≠ 0 := by
    intro h; apply hX0; rw [hXT, h, Matrix.mul_zero]
  obtain ⟨R, hRh, hRd, hRn⟩ := herm_core hσ h2 hfix hm hTh hT0
  have hVX : R * J * X = R * T := by rw [hT, Matrix.mul_assoc]
  obtain ⟨E, hE1, hE2⟩ := exists_inv_one_add (R * T) hRd
  refine ⟨R * J, E, ?_, by rw [hVX]; exact hE1, by rw [hVX]; exact hE2, ?_⟩
  · rw [adjM_mul, hRh, hJa]
    calc J * (R * J) + J * R * J = J * R * J + J * R * J := by simp only [Matrix.mul_assoc]
      _ = 0 := h2' _
  · intro b hb
    rw [char2_sub h2] at hb
    obtain ⟨d, hd⟩ := scalar_of_inv h2 (by omega) (P := R * J) (Q := X) (E := E)
      (by rw [hVX]; exact hE1) hb
    apply hRn (σ d)
    have h3 : T * R = d • (1 : Matrix (Fin m) (Fin m) K) := by
      have : J * (T * R) * J = d • (1 : Matrix (Fin m) (Fin m) K) := by
        rw [← hd, hXT]; simp only [Matrix.mul_assoc]
      calc T * R = (J * J) * (T * R) * (J * J) := by rw [hJJ, Matrix.one_mul, Matrix.mul_one]
        _ = J * (J * (T * R) * J) * J := by simp only [Matrix.mul_assoc]
        _ = d • (1 : Matrix (Fin m) (Fin m) K) := by
          rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJJ]
    have h4 := congrArg (adjM σ) h3
    rw [adjM_mul, hTh, hRh, adjM_smul, adjM_one] at h4
    exact h4

end

end CFSG.LeanEval.Ore.SUn.Small2
