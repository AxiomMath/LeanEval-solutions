module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

local notation "conj" => starRingEnd ℂ

/-- The complete character sum in Petrow–Young (Annals 2020), equation (1.9).
The conjugations were checked against the typeset published formula. -/
noncomputable def localCharacterSum {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t : ZMod q, ∑ u : ZMod q,
    χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1)

/-- Consecutive residues cannot both be units modulo an even integer. -/
theorem not_isUnit_and_add_one_of_even {q : ℕ} (hq : 2 ∣ q) (t : ZMod q) :
    ¬ (IsUnit t ∧ IsUnit (t + 1)) := by
  intro ⟨ht, ht1⟩
  let f : ZMod q →+* ZMod 2 := ZMod.castHom hq (ZMod 2)
  have htwo : ∀ x : ZMod 2, IsUnit x → x = 1 := by
    intro x hx
    fin_cases x
    · exact (not_isUnit_zero hx).elim
    · rfl
  have h0 : f t = 1 := htwo _ (ht.map f)
  have h1 : f (t + 1) = 1 := htwo _ (ht1.map f)
  rw [map_add, map_one, h0] at h1
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) h1

/-- The even local factor vanishes termwise, with no primitivity assumption. -/
theorem consecutive_character_product_eq_zero_of_even {q : ℕ} (hq : 2 ∣ q)
    (χ : DirichletCharacter ℂ q) (t : ZMod q) :
    χ t * conj (χ (t + 1)) = 0 := by
  by_cases ht : IsUnit t
  · have ht1 : ¬ IsUnit (t + 1) := fun h => not_isUnit_and_add_one_of_even hq t ⟨ht,h⟩
    rw [χ.map_nonunit ht1, map_zero, mul_zero]
  · rw [χ.map_nonunit ht, zero_mul]

/-- In particular, the prime and prime-square character sums at p=2 are zero. -/
theorem localCharacterSum_eq_zero_of_even {q : ℕ} [NeZero q] (hq : 2 ∣ q)
    (χ ψ : DirichletCharacter ℂ q) : localCharacterSum χ ψ = 0 := by
  unfold localCharacterSum
  simp only [consecutive_character_product_eq_zero_of_even hq χ, zero_mul,
    Finset.sum_const_zero]

/-- The elementary bound before invoking cancellation. -/
theorem norm_localCharacterSum_le {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) : ‖localCharacterSum χ ψ‖ ≤ (q : ℝ) ^ 2 := by
  unfold localCharacterSum
  calc
    ‖∑ t : ZMod q, ∑ u : ZMod q,
        χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1)‖ ≤
        ∑ t : ZMod q, ∑ u : ZMod q, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro t _
      apply norm_sum_le_of_le
      intro u _
      simp only [norm_mul, norm_conj]
      have hm {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx hy0).trans (by simpa using hy)
      exact hm (hm (hm (hm (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
        (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _) (χ.norm_le_one _))
        (norm_nonneg _) (ψ.norm_le_one _)
    _ = _ := by simp [pow_two]

end DirichletWeylBound
