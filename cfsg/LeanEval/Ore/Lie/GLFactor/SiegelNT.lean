module

public import LeanEval.Ore.Lie.GLFactor.SiegelNTSmall
public import LeanEval.Ore.Lie.GLFactor.SiegelGlue

/-!
# `glf_siegel_nt`: non-scalar, non-transvection `A ∈ SL_n(K)` is `D C⁻¹`, `D ~ C` Siegel-regular
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

/-- `|K| ≥ 4`: regular `L U` factorisation and the triangular Siegel glue -/
theorem siegel_nt_big (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hrk : ((A : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      (A : Matrix (Fin n) (Fin n) K) =
        (D : Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hAc : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin (k+2)) K) := by
    intro hc
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    apply hA r
    have : (A : Matrix (Fin (k+2)) (Fin (k+2)) K) = Matrix.scalar (Fin (k+2)) r := hr.symm
    rw [this]
    simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  obtain ⟨P, L, U, hL, hU, hAeq⟩ := regular_LU_ge4 (k+2) hn K h4 A hAc hrk
  obtain ⟨w, hw0, -, hw2⟩ := exists_nontriv_elem h4
  obtain ⟨s, g, hs1, hs2, hs3, hs4, hLU⟩ := glue_siegel hw0 hw2 L U hL hU
  have hP1 : ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
      (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by rw [← Units.val_mul]; simp
  have hP2 : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) *
      ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
    rw [← Units.val_mul]; simp
  refine ⟨P * s * P⁻¹, P * (g * s * g⁻¹) * P⁻¹, isConj_iff.2 ⟨P * g * P⁻¹, by group⟩, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact siegel_conj hP1 hP2 hs1
  · rw [Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul]
    have := siegel_conj (s := (s : Matrix (Fin (k+2)) (Fin (k+2)) K)ᵀ)
      (P := ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K)ᵀ)
      (Pi := (P : Matrix (Fin (k+2)) (Fin (k+2)) K)ᵀ)
      (by rw [← Matrix.transpose_mul, hP1, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, hP2, Matrix.transpose_one]) hs2
    simpa [Matrix.mul_assoc] using this
  · have e : (P * s * P⁻¹) * (P * (g * s * g⁻¹) * P⁻¹)⁻¹ = P * (s * (g * s * g⁻¹)⁻¹) * P⁻¹ := by
      group
    have e2 : ((P * (s * (g * s * g⁻¹)⁻¹) * P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) =
        (P : Matrix (Fin (k+2)) (Fin (k+2)) K) *
          ((s * (g * s * g⁻¹)⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
          ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) := by
      rw [Units.val_mul, Units.val_mul]
    rw [← Units.val_mul, e, e2, hLU, hAeq]

theorem rank_ge_two {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (h0 : N ≠ 0)
    (h1 : ¬ ∃ u v : Fin n → K, vecMulVec u v = N) : 2 ≤ N.rank := by
  by_contra h
  have : N.rank = 0 ∨ N.rank = 1 := by omega
  rcases this with h | h
  · exact h0 (rank_eq_zero_imp h)
  · obtain ⟨a, c, -, -, hM⟩ := GLCore.exists_vecMulVec_of_rank_eq_one N h
    exact h1 ⟨a, c, hM.symm⟩

/-- **GLF-Siegel, non-transvection case** (for `q = 3` also excluding `-transvections`, which
the consumer `glf_siegel_servable` supplies). -/
theorem glf_siegel_nt (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (htr : ¬ ∃ (u v : Fin n → K), vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (hneg : Nat.card K = 3 → ¬ ∃ (u v : Fin n → K), vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      (A : Matrix (Fin n) (Fin n) K) = D * C⁻¹ := by
  have hr1 : 2 ≤ ((A : Matrix (Fin n) (Fin n) K) - 1).rank := by
    refine rank_ge_two _ (fun h => hA 1 (by rw [one_smul]; exact sub_eq_zero.1 h)) htr
  have hc : 1 < Nat.card K := Finite.one_lt_card
  by_cases h2 : Nat.card K = 2
  · exact siegel_nt_two h2 hn (A : Matrix (Fin n) (Fin n) K) A.2 (Or.inr hr1)
  by_cases h3 : Nat.card K = 3
  · refine siegel_nt_three h3 hn (A : Matrix (Fin n) (Fin n) K) A.2 (Or.inr ⟨hr1, rank_ge_two _ ?_ (hneg h3)⟩)
    intro h
    apply hA (-1)
    rw [neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h
  · exact siegel_nt_big (by omega) n hn A hA (by omega)

end CFSG.LeanEval.Ore
