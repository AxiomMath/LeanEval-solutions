module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BinomialCharacterBound
public import LeanEval.Chowla.ChowlaDraft.ShortIntervalBinomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Short sums of quadratic characters

Defines `quadraticShortCharacterSum` and the deep-input proposition `QuadraticShortCharacterBound`; conditional corollaries give long- and short-range power-saving bounds.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- The integer-valued character sum over a translated polynomial degree interval. -/
noncomputable def quadraticShortCharacterSum (E : F[X])
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (a : F[X]) (t : ℕ) : ℤ :=
  ∑' s : Polynomial.degreeLT F t, χ (Ideal.Quotient.mk (Ideal.span {E}) (a+s.val))

/-- The specialized geometric short-character estimate needed by the cancellation argument.
This proposition is an explicit deep input; no theorem here asserts that it holds. -/
def QuadraticShortCharacterBound : Prop :=
  ∀ (E : F[X]), E.Monic → Squarefree E →
    ∀ (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
      ∀ (a : F[X]) (t : ℕ), t ≤ E.natDegree →
        ‖quadraticShortCharacterSum F E χ a t‖ ≤
          (Real.sqrt (Nat.card F) + 1) * ((E.natDegree-1).choose t : ℝ) *
            (Nat.card F : ℝ) ^ ((t : ℝ) / 2)

variable {F}

/-- The conditional long-interval clause of Corollary 2.7, including `t=0`. -/
theorem quadratic_short_character_bound_long (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ) ^ ((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree) (hmt : η*(E.natDegree : ℝ) ≤ t) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F) + 1) * (Nat.card F : ℝ)^((1-β)*(t : ℝ)) := by
  have hq : (1 : ℝ) < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card
  have hc : ((E.natDegree-1).choose t : ℝ) * (Nat.card F : ℝ)^((t : ℝ)/2) ≤
      (Nat.card F : ℝ)^((1-β)*(t : ℝ)) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · exact binomial_character_bound hq hη E.natDegree t htpos hmt hscale
  calc
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F) + 1) * ((E.natDegree-1).choose t : ℝ) *
          (Nat.card F : ℝ)^((t : ℝ)/2) := hbound E hE hs χ hχ hne a t ht
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- The conditional shorter-interval clause of Corollary 2.7. The final exponent
uses `T`, while the character sum runs over degree less than `t`. -/
theorem quadratic_short_character_bound_short (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ) ^ ((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (ht : t ≤ E.natDegree)
    (htm : (t : ℝ) ≤ η*(E.natDegree : ℝ)) (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F) + 1) * (Nat.card F : ℝ)^((1-β)*(T : ℝ)) := by
  have hq : (1 : ℝ) < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card
  have hc := short_interval_binomial_character_bound hq hη hη1 E.natDegree t T htm hmT hscale
  calc
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F) + 1) * ((E.natDegree-1).choose t : ℝ) *
          (Nat.card F : ℝ)^((t : ℝ)/2) := hbound E hE hs χ hχ hne a t ht
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- Both numerical clauses under the full parameter hypotheses of Corollary 2.7.
The geometric estimate remains the explicit hypothesis `hbound`. -/
theorem quadratic_short_character_corollary (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (_hβ0 : 0 < β) (_hβ1 : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ) ^ ((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) :
    (∀ t : ℕ, t ≤ E.natDegree → η*(E.natDegree : ℝ) ≤ t →
      ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F) + 1) * (Nat.card F : ℝ)^((1-β)*(t : ℝ))) ∧
    (∀ t T : ℕ, t ≤ E.natDegree → (t : ℝ) ≤ η*(E.natDegree : ℝ) →
      η*(E.natDegree : ℝ) ≤ T → ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F) + 1) * (Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  exact ⟨fun t ht hmt ↦ quadratic_short_character_bound_long hbound hη hscale
    E hE hs χ hχ hne a t ht hmt,
    fun t T ht htm hmT ↦ quadratic_short_character_bound_short hbound hη hη1 hscale
      E hE hs χ hχ hne a t T ht htm hmT⟩

/-- A uniform conditional bound for any shorter interval inside an admissible length `T`. -/
theorem quadratic_short_character_bound_of_le (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ) ^ ((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (ht : t ≤ E.natDegree) (htT : t ≤ T)
    (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F) + 1) * (Nat.card F : ℝ)^((1-β)*(T : ℝ)) := by
  by_cases htm : (t : ℝ) ≤ η*(E.natDegree : ℝ)
  · exact quadratic_short_character_bound_short hbound hη hη1 hscale
      E hE hs χ hχ hne a t T ht htm hmT
  · have hq : (1 : ℝ) < Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.one_lt_card
    apply (quadratic_short_character_bound_long hbound hη hscale
      E hE hs χ hχ hne a t ht (le_of_not_ge htm)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (by linarith)

end ChowlaAndTwinPrimeOverFqT
