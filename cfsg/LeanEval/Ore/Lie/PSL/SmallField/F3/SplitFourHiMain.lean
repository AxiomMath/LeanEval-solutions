module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiPair

/-!
`n = 4`, `rank (A - 1) ≥ 3`, `rank (A + 1) ≥ 3`: the counting case.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem add_one_eq_sub_one_sub_one (hK : Fintype.card K = 3) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A + 1 = (A - 1) - 1 := by
  have h3 := hi_three_eq_zero hK
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
    linear_combination h3
  · simp [h]

theorem rank_A_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : IsUnit A.det) : A.rank = n := by
  have := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).2 h)
  simpa using this

theorem four_hi_rN3 (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hrk : 3 ≤ (A - 1).rank)
    (hN3 : 3 ≤ (A + 1).rank) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  have hAu : IsUnit A.det := by rw [hA.1]; exact isUnit_one
  have hNe := add_one_eq_sub_one_sub_one hK A
  have hA' : ((A - 1) + 1).rank = 2 + 2 := by rw [sub_add_cancel]; exact rank_A_eq A hAu
  have hN' : 2 ≤ ((A - 1) - 1).rank := by rw [← hNe]; omega
  have hcorner : 5 ≤ 2 + 2 ∨ 3 ≤ ((A - 1) - 1).rank := Or.inr (by rw [← hNe]; exact hN3)
  obtain ⟨l, hlc, h1, hc', h5, h6⟩ := exists_l3 hK (n := 2 + 2) (by omega) (A - 1) r0 c0 hc hrk hA' hN' hcorner
  have hind := indep3 (A - 1) r0 l hr h1 hc'
  obtain ⟨u, hru, hlu, hlMu, hMu⟩ := exists_u3 hK (n := 2 + 2) (by omega) (A - 1) r0 l hind hrk
  have hlM : l ᵥ* (A - 1) ≠ 0 := by
    intro h
    have := hind 0 0 1 (by simp [h])
    exact one_ne_zero this.2.2
  refine split_exists3_of_pair 2 A hA c0 r0 u l hlu hru hlc hMu
    (by rw [Matrix.dotProduct_mulVec]; exact hlMu) hlM ?_ ?_
  · by_cases h4 : 4 ≤ (A - 1).rank
    · exact Or.inl h4
    · right; left
      have h3 : (A - 1).rank = 3 := by omega
      exact ⟨h3, exists_ker_of_not_range _ _ (h5 h3)⟩
  · by_cases h4 : 4 ≤ (A + 1).rank
    · exact Or.inl h4
    · right; left
      have h3 : (A + 1).rank = 3 := by omega
      refine ⟨h3, ?_⟩
      have := h6 (by rw [← hNe]; omega)
      rw [← hNe] at this
      exact exists_ker_of_not_range _ _ this

end CFSG.LeanEval.Ore.F3
