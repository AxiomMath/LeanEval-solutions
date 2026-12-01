module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorBound
public import LeanEval.Chowla.ChowlaDraft.QuadraticPrimitiveBoundAdapter

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Short quadratic sums with subexponential loss

Defines `QuadraticShortBoundWithLoss` and proves the primitive short-sum bound upgraded to arbitrary squarefree moduli at the cost of a subexponential factor from the inactive part (`quadratic_subexponential_bound_of_primitive`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Classical
variable {F : Type*} [Field F] [Fintype F]

/-- The all-character interface with an explicit degree loss and one uniform constant. -/
def QuadraticShortBoundWithLoss (F : Type*) [Field F] [Fintype F] (δ C : ℝ) : Prop :=
  ∀ (E : F[X]), E.Monic → Squarefree E →
    ∀ (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
      ∀ (a : F[X]) (t : ℕ), t ≤ E.natDegree →
        ‖quadraticShortCharacterSum F E χ a t‖ ≤
          C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ))*
            ((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2)

/-- The number of inactive-prime subsets has arbitrarily small exponential growth,
uniformly in the modulus and its character. -/
theorem quadratic_inactive_factor_subexponential (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
      (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ),
      (2 : ℝ)^(normalizedFactors (quadraticInactiveModulus hE hs χ)).toFinset.card ≤
        K*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)) := by
  obtain ⟨K,hK,hdiv⟩ := card_monicDivisors_le_const_rpow (F := F) δ hδ
  refine ⟨K,hK,fun E hE hs χ => ?_⟩
  let D := quadraticInactiveModulus hE hs χ
  have hD : D.Monic := quadraticInactiveModulus_monic hE hs χ
  have hsD : Squarefree D := (quadratic_conductor_squarefree_coprime hE hs χ).2.1
  have hdeg : D.natDegree ≤ E.natDegree := by
    apply natDegree_le_of_dvd _ hE.ne_zero
    exact ⟨quadraticActiveConductor hE hs χ,
      (quadratic_conductor_mul_inactive hE hs χ).symm.trans (mul_comm _ _)⟩
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  calc
    _ = (Nat.card (monicDivisors D) : ℝ) := by
      rw [card_monicDivisors_squarefree hD hsD, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ K*(Nat.card F : ℝ)^(δ*(D.natDegree : ℝ)) := hdiv D hD.ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) hδ.le)) hK.le

/-- The primitive hypothesis implies the all-character estimate with every positive
loss. The constant is chosen before the modulus, character, offset and interval. -/
theorem quadratic_subexponential_bound_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ QuadraticShortBoundWithLoss F δ C := by
  obtain ⟨K,hK,hKbound⟩ := quadratic_inactive_factor_subexponential (F := F) δ hδ
  refine ⟨K*A,mul_pos hK (zero_lt_one.trans_le hA),fun E hE hs χ hχ hnχ a t ht => ?_⟩
  apply (quadratic_imprimitive_bound_of_primitive hA hbound hF hE hs χ hχ hnχ a t ht).trans
  calc
    _ ≤ (K*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)))*
        A*((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (hKbound E hE hs χ) (zero_le_one.trans hA)
    _ = _ := by ring

end
end ChowlaAndTwinPrimeOverFqT
