module

public import LeanEval.Ore.Lie.PSL.SmallField.RegConj
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs

/-!
# Regular unit triangular matrices are regular unipotent
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix CFSG.LeanEval.Ore

variable {K : Type*} [Field K] {n : ℕ}

theorem lower_pow_ne (N : Matrix (Fin n) (Fin n) K) (hlow : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0)
    (hsub : ∀ i j : Fin n, i.val = j.val + 1 → N i j ≠ 0) (k : ℕ) :
    (∀ i j : Fin n, i.val < j.val + k → (N ^ k) i j = 0) ∧
    (∀ i j : Fin n, i.val = j.val + k → (N ^ k) i j ≠ 0) := by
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
      · exact mul_ne_zero (hsub i ⟨j.val + k, hl⟩ (by simp; omega)) (ih2 ⟨j.val + k, hl⟩ j rfl)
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

theorem isRegUnip_of_lower_ne (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hlow : ∀ i j : Fin (n + 1), i.val ≤ j.val → N i j = 0)
    (hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → N i j ≠ 0) :
    IsRegUnip (N + 1) := by
  have e : N + 1 - 1 = N := by abel
  refine ⟨?_, ?_⟩
  · rw [e]
    intro h
    have := (lower_pow_ne N hlow hsub n).2 ⟨n, by omega⟩ 0 (by simp)
    have h0 : (N ^ (n + 1 - 1)) ⟨n, by omega⟩ 0 = 0 := by rw [h]; rfl
    simp only [Nat.add_sub_cancel] at h0
    exact this h0
  · rw [e]
    ext i j
    exact (lower_pow_ne N hlow hsub (n + 1)).1 i j (by omega)

theorem isRegUnip_of_regLower {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : RegUnitLower L) :
    IsRegUnip L := by
  obtain ⟨h1, h2, h3⟩ := h
  have : L = (L - 1) + 1 := by abel
  rw [this]
  refine isRegUnip_of_lower_ne _ (fun i j hij => ?_) (fun i j hij => ?_)
  · rcases hij.lt_or_eq with h | h
    · simp [Matrix.sub_apply, h1 i j h, Matrix.one_apply_ne (Fin.ne_of_lt h)]
    · have : i = j := Fin.ext h
      subst this; simp [h2]
  · have hne : i ≠ j := by intro e; subst e; omega
    simpa [Matrix.sub_apply, Matrix.one_apply_ne hne] using h3 i j hij.symm

theorem isRegUnip_transpose {B : Matrix (Fin n) (Fin n) K} (h : IsRegUnip B) : IsRegUnip Bᵀ := by
  obtain ⟨h1, h2⟩ := h
  have e : ∀ k, (Bᵀ - 1) ^ k = ((B - 1) ^ k)ᵀ := by
    intro k
    rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [e]; intro h; exact h1 (Matrix.transpose_eq_zero.1 h)
  · rw [e, h2]; simp

theorem isRegUnip_of_regUpper {U : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : RegUnitUpper U) :
    IsRegUnip U := by
  obtain ⟨h1, h2, h3⟩ := h
  have hL : RegUnitLower Uᵀ :=
    ⟨fun i j hij => h1 j i hij, fun i => h2 i, fun i j hij => h3 j i hij⟩
  have := isRegUnip_transpose (isRegUnip_of_regLower hL)
  simpa using this

end CFSG.LeanEval.Ore.ExcSmall
