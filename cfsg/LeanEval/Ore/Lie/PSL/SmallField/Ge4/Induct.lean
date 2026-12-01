module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.StepSorry
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import LeanEval.Ore.Lie.PSL.Sourour

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem regL_blk {m : ℕ} {K : Type*} [Field K] (l : Fin m → K) (L' : Matrix (Fin m) (Fin m) K)
    (hL' : RegUnitLower L') (hl : m = 0 ∨ ∀ i : Fin m, (i : ℕ) = 0 → l i ≠ 0) :
    RegUnitLower (blk (1 : K) 0 l L') := by
  obtain ⟨h0, h1, h2⟩ := hL'
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd hij (lt_irrefl _)
    · simp
    · exact absurd hij (by simp [Fin.lt_def, -Fin.val_fin_lt])
    · simpa using h0 i j (Fin.succ_lt_succ_iff.1 hij)
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp
    · simpa using h1 i
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp at hij
    · simp at hij
    · simp only [blk_succ_zero]
      rcases hl with h | h
      · exact absurd i.2 (by omega)
      · exact h i (by simpa using hij)
    · simp only [blk_succ_succ]
      exact h2 i j (by simpa using hij)

theorem regU_blk {m : ℕ} {K : Type*} [Field K] (u : Fin m → K) (U' : Matrix (Fin m) (Fin m) K)
    (hU' : RegUnitUpper U') (hu : m = 0 ∨ ∀ j : Fin m, (j : ℕ) = 0 → u j ≠ 0) :
    RegUnitUpper (blk (1 : K) u 0 U') := by
  obtain ⟨h0, h1, h2⟩ := hU'
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (by simp [Fin.lt_def, -Fin.val_fin_lt])
    · simp
    · simpa using h0 i j (Fin.succ_lt_succ_iff.1 hij)
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp
    · simpa using h1 i
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp at hij
    · simp only [blk_zero_succ]
      rcases hu with h | h
      · exact absurd j.2 (by omega)
      · exact h j (by simpa using hij)
    · simp at hij
    · simp only [blk_succ_succ]
      exact h2 i j (by simpa using hij)


theorem vecMul_blk_zero {m : ℕ} {K : Type*} [Field K] (a : K) (r c : Fin m → K)
    (D : Matrix (Fin m) (Fin m) K) (w : Fin (m+1) → K) :
    (w ᵥ* blk a r c D) 0 = w 0 * a + ∑ i : Fin m, w i.succ * c i := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem blk_mulVec_zero {m : ℕ} {K : Type*} [Field K] (a : K) (r c : Fin m → K)
    (D : Matrix (Fin m) (Fin m) K) (w : Fin (m+1) → K) :
    (blk a r c D *ᵥ w) 0 = a * w 0 + ∑ j : Fin m, r j * w j.succ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem decomp_ge4 (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) :
    ∀ (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) K), GoodMat A → A.det = 1 →
      ∀ (ρ κ : Fin (m+2) → K), ρ ≠ 0 → κ ≠ 0 →
      ∃ (P : (Matrix (Fin (m+2)) (Fin (m+2)) K)ˣ) (L U : Matrix (Fin (m+2)) (Fin (m+2)) K),
        RegUnitLower L ∧ RegUnitUpper U ∧
        A = (P : Matrix (Fin (m+2)) (Fin (m+2)) K) * (L * U) * (↑P⁻¹ : Matrix (Fin (m+2)) (Fin (m+2)) K) ∧
        (ρ ᵥ* (P : Matrix (Fin (m+2)) (Fin (m+2)) K)) 0 ≠ 0 ∧
        ((↑P⁻¹ : Matrix (Fin (m+2)) (Fin (m+2)) K) *ᵥ κ) 0 ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro A hA hdet ρ κ hρ hκ
    obtain ⟨P, l, u, hl, hu, hP, h1, h2⟩ := base_ge4 K h4 A hA hdet ρ κ hρ hκ
    refine ⟨P, !![1, 0; l, 1], !![1, u; 0, 1], ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hP, h1, h2⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  | succ m ih =>
    intro A hA hdet ρ κ hρ hκ
    obtain ⟨B, r, c, D, hAeq, hr, hc, hS, hρB, hκB⟩ :=
      step_ge4 K h4 (m+2) (by omega) A hA hdet ρ κ hρ hκ
    set S : Matrix (Fin (m+2)) (Fin (m+2)) K := D - vecMulVec c r with hSdef
    have hdetS : S.det = 1 := by
      have h1 : A.det = (blk 1 r c D).det := by rw [hAeq, det_units_conj']
      rw [det_blk 1 one_ne_zero r c D, inv_one, one_smul, one_mul] at h1
      rw [← hdet, h1]
    obtain ⟨Q, L', U', hL', hU', hQ, hQ1, hQ2⟩ := ih S hS hdetS r c hr hc
    set Qm : Matrix (Fin (m+2)) (Fin (m+2)) K := (Q : Matrix (Fin (m+2)) (Fin (m+2)) K) with hQm
    set Qi : Matrix (Fin (m+2)) (Fin (m+2)) K := ((Q⁻¹ : (Matrix (Fin (m+2)) (Fin (m+2)) K)ˣ) :
      Matrix (Fin (m+2)) (Fin (m+2)) K) with hQi
    have hQQi : Qm * Qi = 1 := Units.mul_inv Q
    have hQiQ : Qi * Qm = 1 := Units.inv_mul Q
    set l : Fin (m+2) → K := Qi *ᵥ c with hl
    set u : Fin (m+2) → K := r ᵥ* Qm with hu
    let Qt : (Matrix (Fin (m+3)) (Fin (m+3)) K)ˣ :=
      ⟨blk 1 0 0 Qm, blk 1 0 0 Qi, by rw [blk_diag_mul, hQQi, blk_one],
        by rw [blk_diag_mul, hQiQ, blk_one]⟩
    have hkey : blk 1 r c D * blk 1 0 0 Qm = blk 1 0 0 Qm * (blk 1 0 l L' * blk 1 u 0 U') := by
      rw [blk_mul 1 r c D, blk_mul 1 0 l L']
      refine Eq.trans ?_ (blk_mul (1 : K) (0 : Fin (m+2) → K) 0 Qm _ _ _ _).symm
      refine blk_congr (by simp) ?_ ?_ ?_
      · funext j
        simp [hu, Matrix.vecMul, dotProduct]
      · funext i
        simp [hl, Matrix.mulVec_mulVec, hQQi]
      · have h1 : Qm * (L' * U') = S * Qm := by
          rw [hQ]; simp only [mul_assoc, hQiQ, mul_one]
        have h2 : Qm * vecMulVec l u = vecMulVec c (r ᵥ* Qm) := by
          rw [mul_vecMulVec', hl, Matrix.mulVec_mulVec, hQQi, Matrix.one_mulVec]
        have hD : D = S + vecMulVec c r := by simp [hSdef]
        have E : D * Qm = Qm * (vecMulVec l u + L' * U') := by
          rw [Matrix.mul_add, h1, h2, hD, Matrix.add_mul, vecMulVec_mul']
          exact add_comm _ _
        funext i j
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add]
        exact congr_fun (congr_fun E i) j
    refine ⟨B * Qt, blk 1 0 l L', blk 1 u 0 U', regL_blk l L' hL' ?_, regU_blk u U' hU' ?_, ?_, ?_, ?_⟩
    · right; intro i hi
      have : i = 0 := Fin.ext hi
      subst this; exact hQ2
    · right; intro j hj
      have : j = 0 := Fin.ext hj
      subst this; exact hQ1
    · have hQt : (Qt : Matrix (Fin (m+3)) (Fin (m+3)) K) = blk 1 0 0 Qm := rfl
      have hQti : (↑Qt⁻¹ : Matrix (Fin (m+3)) (Fin (m+3)) K) = blk 1 0 0 Qi := rfl
      have h2 : blk 1 r c D = (Qt : Matrix (Fin (m+3)) (Fin (m+3)) K) *
          (blk 1 0 l L' * blk 1 u 0 U') * (↑Qt⁻¹ : Matrix (Fin (m+3)) (Fin (m+3)) K) := by
        rw [hQt, ← hkey, hQti, Matrix.mul_assoc, blk_diag_mul, hQQi, blk_one, Matrix.mul_one]
      rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
      conv_lhs => rw [hAeq, h2]
      simp only [Matrix.mul_assoc]
    · rw [Units.val_mul, ← Matrix.vecMul_vecMul]
      show ((ρ ᵥ* (B : Matrix (Fin (m+3)) (Fin (m+3)) K)) ᵥ* blk 1 0 0 Qm) 0 ≠ 0
      rw [vecMul_blk_zero]; simpa using hρB
    · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
      show (blk 1 0 0 Qi *ᵥ ((↑B⁻¹ : Matrix (Fin (m+3)) (Fin (m+3)) K) *ᵥ κ)) 0 ≠ 0
      rw [blk_mulVec_zero]; simpa using hκB

end CFSG.LeanEval.Ore
