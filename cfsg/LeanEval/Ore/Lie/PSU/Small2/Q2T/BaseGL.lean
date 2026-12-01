module

public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Base4
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Transfer

/-!
# Piece C3, base case as group elements of `SU_4`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem exists_omega (hK : Nat.card K = 4) (hσ : ∀ x, σ x = x ^ 2) :
    ∃ ω : K, ω ^ 2 + ω + 1 = 0 ∧ (2 : K) = 0 := by
  obtain ⟨β, hβ⟩ := exists_beta_two hK hσ
  have h2 := two_eq_zero_of_card hK
  rw [hσ] at hβ
  exact ⟨β, by linear_combination hβ + h2, h2⟩

/-- the transvection `1 + E₀₃` as a group element -/
theorem exists_gl_T : ∃ t : GL (Fin 4) K, (t : Matrix (Fin 4) (Fin 4) K) = mT := by
  have : (mT : Matrix (Fin 4) (Fin 4) K).det ≠ 0 := by
    simp [mT, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ this, rfl⟩

theorem base4_comm (hK : Nat.card K = 4) (hσ : ∀ x, σ x = x ^ 2) :
    ∃ a ∈ SUn σ 4, ∃ b ∈ SUn σ 4, ∃ t : GL (Fin 4) K,
      (t : Matrix (Fin 4) (Fin 4) K) = mT ∧ a * b * a⁻¹ * b⁻¹ = t := by
  obtain ⟨ω, hω, h2⟩ := exists_omega (σ := σ) hK hσ
  obtain ⟨t, ht⟩ := exists_gl_T (K := K)
  have hA : (mA ω).det ≠ 0 := by rw [det_mA h2 hω hσ]; exact one_ne_zero
  have hB : (mB ω).det ≠ 0 := by rw [det_mB h2 hω hσ]; exact one_ne_zero
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero (mA ω) hA
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero (mB ω) hB
  have ha : (a : Matrix (Fin 4) (Fin 4) K) = mA ω := rfl
  have hb : (b : Matrix (Fin 4) (Fin 4) K) = mB ω := rfl
  refine ⟨a, ⟨?_, by rw [ha]; exact det_mA h2 hω hσ⟩, b, ⟨?_, by rw [hb]; exact det_mB h2 hω hσ⟩,
    t, ht, ?_⟩
  · show adjN σ (a : Matrix (Fin 4) (Fin 4) K) * Jn 4 * (a : Matrix (Fin 4) (Fin 4) K) = Jn 4
    rw [ha]; exact uni_mA h2 hω hσ
  · show adjN σ (b : Matrix (Fin 4) (Fin 4) K) * Jn 4 * (b : Matrix (Fin 4) (Fin 4) K) = Jn 4
    rw [hb]; exact uni_mB h2 hω hσ
  · have : a * b = t * b * a := by
      apply Units.ext
      simp only [Units.val_mul, ha, hb, ht]
      exact comm_mAB h2 hω hσ
    calc a * b * a⁻¹ * b⁻¹ = t * b * a * a⁻¹ * b⁻¹ := by rw [this]
      _ = t := by group

end CFSG.LeanEval.Ore.SUn.Q2T
