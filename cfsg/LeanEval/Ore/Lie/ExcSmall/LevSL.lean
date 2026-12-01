module

public import LeanEval.Ore.Lie.PSL.Cyclic
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4
public import LeanEval.Ore.Lie.ExcSmall.LevSLTransv
public import LeanEval.Ore.Lie.ExcSmall.LevSLTwo

/-!
# Every non-central element of `SL_n(K)`, `|K| ≥ 4`, is a product of two regular unipotents

Input for route P (`LeviFactor`).  Numerically true for all tested `(n, q)` with `n ≥ 3`
(also `q = 2, 3`) and for `n = 2`, `q ≥ 3`.  Start from the PSL small/large-field work:
`regular_LU_ge4` (`Lie/PSL/SmallField/Ge4.lean`: non-scalar non-transvection `A` is conjugate
to `L * U`, `L`, `U` regular unitriangular; `RegUnitLower/Upper ⇒ IsRegUnip`), handle
transvections separately, and `n = 2` by hand.  Owner of the PSL files: 4b0d4149.
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix CFSG.LeanEval.Ore

/-- a non-scalar `2 × 2` matrix of determinant `1` and trace `2` is `1 + v wᵀ`, `w ⬝ v = 0` -/
theorem two_transv {K : Type} [Field K] (a b c d : K) (hd : a * d - b * c = 1) (ht : a + d = 2)
    (hns : ¬ (b = 0 ∧ c = 0 ∧ a = d)) :
    ∃ v w : Fin 2 → K, w ≠ 0 ∧ w ⬝ᵥ v = 0 ∧ (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) =
      1 + vecMulVec v w := by
  have hd1 : d = 2 - a := by linear_combination ht
  subst hd1
  have hbc : b * c = -(a - 1) ^ 2 := by linear_combination -hd
  by_cases ha : a = 1
  · subst ha
    have hbc0 : b * c = 0 := by simpa using hbc
    by_cases hc : c = 0
    · have hb : b ≠ 0 := fun hb => hns ⟨hb, hc, by norm_num⟩
      refine ⟨![b, 0], ![0, 1], ?_, ?_, ?_⟩
      · intro h; have := congrFun h 1; simp at this
      · simp [dotProduct, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [hc] <;> ring
    · have hb : b = 0 := by simpa [hc] using hbc0
      refine ⟨![0, c], ![1, 0], ?_, ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · simp [dotProduct, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [hb] <;> ring
  · have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha
    refine ⟨![a - 1, c], ![1, b / (a - 1)], ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · simp [dotProduct, Fin.sum_univ_two]
      field_simp
      linear_combination hbc
    · ext i j; fin_cases i <;> fin_cases j <;> simp
      · field_simp
      · field_simp; linear_combination -hbc

theorem regunip_factor_ge4 (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (h4 : 4 ≤ Nat.card K) (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    ∃ B C : Matrix (Fin n) (Fin n) K, IsRegUnip B ∧ IsRegUnip C ∧
      (A : Matrix (Fin n) (Fin n) K) = B * C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hns : ∀ c : K, (A : Matrix (Fin (m+2)) (Fin (m+2)) K) ≠ c • 1 := by
    intro c hc
    apply hA
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    show (g : Matrix (Fin (m+2)) (Fin (m+2)) K) * A = A * g
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : 3 ≤ Nat.card K := by omega
  have transv : ∀ v w : Fin (m + 2) → K, w ≠ 0 → w ⬝ᵥ v = 0 →
      (A : Matrix (Fin (m+2)) (Fin (m+2)) K) = 1 + vecMulVec v w →
      ∃ B C : Matrix (Fin (m+2)) (Fin (m+2)) K, IsRegUnip B ∧ IsRegUnip C ∧
        (A : Matrix (Fin (m+2)) (Fin (m+2)) K) = B * C := by
    intro v w hw hwv hAvw
    obtain ⟨B, C, hB, hC, h⟩ := transv_factor h3 v w hw hwv
    exact ⟨B, C, hB, hC, hAvw.trans h⟩
  by_cases htv : (((A : Matrix (Fin (m+2)) (Fin (m+2)) K) - 1).rank = 1)
  · obtain ⟨v, w, hv, hw, hM⟩ := exists_vecMulVec_of_rank_eq_one htv
    have hAvw : (A : Matrix (Fin (m+2)) (Fin (m+2)) K) = 1 + vecMulVec v w := by
      rw [← hM]; simp
    have hwv : w ⬝ᵥ v = 0 := by
      have := A.2
      rw [hAvw, det_one_add_vecMulVec] at this
      simpa using this
    exact transv v w hw hwv hAvw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- n = 2
    have hdet : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.2
    by_cases htr : (A : Matrix (Fin 2) (Fin 2) K).trace = 2
    · obtain ⟨a, b, c, d, hAe⟩ : ∃ a b c d, (A : Matrix (Fin 2) (Fin 2) K) = !![a, b; c, d] :=
        ⟨_, _, _, _, Matrix.eta_fin_two _⟩
      rw [hAe] at hdet htr
      have hd : a * d - b * c = 1 := by simpa [Matrix.det_fin_two_of] using hdet
      have ht : a + d = 2 := by simpa [Matrix.trace_fin_two_of] using htr
      have hns' : ¬ (b = 0 ∧ c = 0 ∧ a = d) := by
        rintro ⟨hb, hc, had⟩
        apply hns a
        rw [hAe]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
      obtain ⟨v, w, hw, hwv, he⟩ := two_transv a b c d hd ht hns'
      exact transv v w hw hwv (hAe.trans he)
    · obtain ⟨B, C, hB, hC, h⟩ := two_factor _ hdet hns htr
      exact ⟨B, C, hB, hC, h⟩
  · -- n ≥ 3
    obtain ⟨P, L, U, hL, hU, hLU⟩ := regular_LU_ge4 (m + 2) (by omega) K h4 A hA htv
    have h1 : (P : Matrix (Fin (m+2)) (Fin (m+2)) K) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (m+2)) K) : Matrix (Fin (m+2)) (Fin (m+2)) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (m+2)) K) : Matrix (Fin (m+2)) (Fin (m+2)) K) *
        (P : Matrix (Fin (m+2)) (Fin (m+2)) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    refine ⟨P * L * ↑P⁻¹, P * U * ↑P⁻¹, F2.isRegUnip_conj _ _ h1 h2 (isRegUnip_of_regLower hL),
      F2.isRegUnip_conj _ _ h1 h2 (isRegUnip_of_regUpper hU), ?_⟩
    rw [hLU]
    calc (P : Matrix (Fin (m+2)) (Fin (m+2)) K) * (L * U) * ↑P⁻¹
        = P * L * (↑P⁻¹ * ↑P) * U * ↑P⁻¹ := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

end CFSG.LeanEval.Ore.ExcSmall
