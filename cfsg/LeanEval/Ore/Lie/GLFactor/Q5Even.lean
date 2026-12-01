module

public import LeanEval.Ore.Lie.GLFactor.Q5Transv
public import LeanEval.Ore.Lie.GLFactor.Repeated

/-!
# `GLF.weak_factor` for `q = 5`, `n` even
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K] [Finite K]

theorem weak_factor_q5even (hK : Nat.card K = 5) (n : ℕ) (hn : 3 ≤ n) (hev : Even n)
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨h5, _⟩ := five_facts hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - 2 * h
    exact one_ne_zero this
  have h3 : (3 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination 2 * h - h5
    exact one_ne_zero this
  have h1' : (2 : K) ≠ 1 := by
    intro h; have : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero this
  have h22 : (2 : K) * 2 ≠ 1 := by
    intro h; apply h3; linear_combination h
  rcases hP with rfl | hnc
  · exact weak_factor_one n hn 2 2 h2 h2 h1' h1' h22 h22
      (by
        have : (2 : K) * 2 ^ (n - 1) = 2 ^ n := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp [pow_succ']
        rw [this]; exact hev.isSquare_pow _)
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 2 := ⟨n - 3, by omega⟩
    have hm : Even (j + 1) := by
      obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
    by_cases hrk : ((P : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) - 1).rank = 1
    · obtain ⟨h, c, hc, hT⟩ := transv_normal hn P hdet hrk
      obtain ⟨s, g₀, w1, w2, w3, w4, w5⟩ := q5_transv hK j hm c
      refine ⟨h, s, g₀, w1, w2, w3, w4, ?_⟩
      apply Units.ext
      rw [hT, w5]
      rfl
    · set A : Matrix.SpecialLinearGroup (Fin (j+1+2)) K := ⟨(P : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K), hdet⟩ with hAdef
      have hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin (j+1+2)) K) := by
        intro hc
        obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
        apply hnc r
        have hPs : (P : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = Matrix.scalar (Fin (j+1+2)) r := hr.symm
        rw [hPs]
        simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      obtain ⟨Pm, L, U, hL, hU, hAeq⟩ := regular_LU_ge4 (j+1+2) hn K (by omega) A hA hrk
      obtain ⟨s, g₀, w1, w2, w3, w4, w5⟩ := q5_generic hK j hm L U hL hU
      refine ⟨Pm⁻¹, s, g₀, w1, w2, w3, w4, ?_⟩
      apply Units.ext
      rw [w5, Units.val_mul, Units.val_mul]
      have hAP : (P : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) * (L * U) *
          ((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) := hAeq
      rw [hAP]
      have h1' : ((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) *
          (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = 1 := by
        rw [← Units.val_mul]; simp
      have e : ((Pm⁻¹⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) =
          (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) := by simp
      rw [e]
      calc ((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) *
            ((Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) * (L * U) *
              ((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K)) *
            (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K)
          = (((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) *
              (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K)) * (L * U) *
            (((Pm⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) *
              (Pm : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K)) := by
            simp only [Matrix.mul_assoc]
        _ = L * U := by rw [h1']; simp

end CFSG.LeanEval.Ore
