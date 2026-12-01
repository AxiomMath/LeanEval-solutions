module

public import LeanEval.Ore.Lie.PSL.SmallField.RegInv

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- A strictly lower triangular matrix with ones on the subdiagonal: its `k`-th power vanishes
above the `k`-th subdiagonal, and has a `1` on it. -/
theorem lower_pow (N : Matrix (Fin n) (Fin n) K) (hlow : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0)
    (hsub : ∀ i j : Fin n, i.val = j.val + 1 → N i j = 1) (k : ℕ) :
    (∀ i j : Fin n, i.val < j.val + k → (N ^ k) i j = 0) ∧
    (∀ i j : Fin n, i.val = j.val + k → (N ^ k) i j = 1) := by
  induction k with
  | zero =>
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · simp only [pow_zero]; rw [Matrix.one_apply_ne]; intro e; subst e; omega
    · have : i = j := Fin.ext (by omega)
      subst this; simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : i.val ≤ l.val
      · rw [hlow i l hl, zero_mul]
      · rw [ih1 l j (by omega), mul_zero]
    · rw [pow_succ', Matrix.mul_apply]
      have hl : j.val + k < n := by omega
      rw [Finset.sum_eq_single ⟨j.val + k, hl⟩]
      · rw [hsub i ⟨j.val + k, hl⟩ (by simp; omega), ih2 ⟨j.val + k, hl⟩ j rfl, one_mul]
      · intro l _ hne
        by_cases hli : i.val ≤ l.val
        · rw [hlow i l hli, zero_mul]
        · have : l.val < j.val + k ∨ l.val > j.val + k := by
            rcases lt_trichotomy l.val (j.val + k) with h | h | h
            · exact Or.inl h
            · exact absurd (Fin.ext h) hne
            · exact Or.inr h
          rcases this with h | h
          · rw [ih1 l j (by omega), mul_zero]
          · omega
      · simp

theorem isRegUnip_of_lower (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hlow : ∀ i j : Fin (n + 1), i.val ≤ j.val → N i j = 0)
    (hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → N i j = 1) :
    CFSG.LeanEval.Ore.IsRegUnip (N + 1) := by
  have e : N + 1 - 1 = N := by abel
  refine ⟨?_, ?_⟩
  · rw [e]
    intro h
    have := (lower_pow N hlow hsub n).2 ⟨n, by omega⟩ 0 (by simp)
    have h0 : (N ^ (n + 1 - 1)) ⟨n, by omega⟩ 0 = 0 := by rw [h]; rfl
    simp only [Nat.add_sub_cancel] at h0
    rw [this] at h0
    exact one_ne_zero h0
  · rw [e]
    ext i j
    exact (lower_pow N hlow hsub (n + 1)).1 i j (by omega)

end CFSG.LeanEval.Ore.F2
