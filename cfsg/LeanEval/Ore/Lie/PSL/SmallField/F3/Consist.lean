module

public import Mathlib

public section

namespace CFSG.LeanEval.Ore.F3

variable {K : Type*} [Field K] [Fintype K]

theorem three_eq_zero (hK : Fintype.card K = 3) : (3 : K) = 0 := by
  obtain ⟨n, hp, hpn⟩ := FiniteField.card K (ringChar K)
  haveI := Fact.mk hp
  have h3 : ringChar K = 3 := by
    have : ringChar K ∣ 3 := by
      rw [← hK, hpn]; exact dvd_pow_self _ (PNat.ne_zero n)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
  have := ringChar.spec K 3
  rw [h3] at this
  exact_mod_cast (this.2 (dvd_refl 3))

theorem two_ne_zero3 (hK : Fintype.card K = 3) : (2 : K) ≠ 0 := by
  intro h
  have h3 := three_eq_zero hK
  have : (1 : K) = 0 := by
    have : (3 : K) = 2 + 1 := by norm_num
    rw [this, h, zero_add] at h3; exact h3
  exact one_ne_zero this

theorem scalar3 (hK : Fintype.card K = 3) (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  have hn : (1 : K) ≠ -1 := by
    intro e
    have : (2 : K) = 0 := by linear_combination e
    exact two_ne_zero3 hK this
  have h01 : (0 : K) ≠ -1 := by simp
  have : ({0, 1, -1, x} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h2.symm]
    · simp [hn, h1.symm]
    · simp [h01, h0.symm, zero_ne_one]
  have := Finset.card_le_univ ({0, 1, -1, x} : Finset K)
  omega

theorem consist_cases (hK : Fintype.card K = 3) {n : ℕ} (r0 l lm : Fin n → K) (hr : r0 ≠ 0)
    (a b c : K) (hrel : a • r0 + b • l + c • lm = 0) (hne : a + b ≠ 0) :
    l = 0 ∨ l = lm ∨ l + lm = 0 ∨ lm = r0 ∨ lm = -r0 ∨ lm - l = r0 ∨ l = -r0 ∨ l + lm = -r0 := by
  rcases scalar3 hK a with rfl | rfl | rfl <;> rcases scalar3 hK b with rfl | rfl | rfl <;>
    rcases scalar3 hK c with rfl | rfl | rfl <;> simp at hne <;>
    first
    | (exfalso; apply hr; linear_combination (norm := module) hrel)
    | (exfalso; apply hr; linear_combination (norm := module) (-1 : K) • hrel)
    | (left; linear_combination (norm := module) hrel)
    | (left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; left; linear_combination (norm := module) hrel)
    | (right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; left; linear_combination (norm := module) hrel)
    | (right; right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; right; left; linear_combination (norm := module) hrel)
    | (right; right; right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; right; right; left; linear_combination (norm := module) hrel)
    | (right; right; right; right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; right; right; right; left; linear_combination (norm := module) hrel)
    | (right; right; right; right; right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; right; right; right; right; left; linear_combination (norm := module) hrel)
    | (right; right; right; right; right; right; left; linear_combination (norm := module) (-1 : K) • hrel)
    | (right; right; right; right; right; right; right; linear_combination (norm := module) hrel)
    | (right; right; right; right; right; right; right; linear_combination (norm := module) (-1 : K) • hrel)

end CFSG.LeanEval.Ore.F3
