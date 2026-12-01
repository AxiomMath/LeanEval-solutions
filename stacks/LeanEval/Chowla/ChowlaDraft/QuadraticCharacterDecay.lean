module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.QuadraticShortLossReserve

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Quadratic character decay

Defines the `QuadraticCharacterDecay` predicate (power-saving decay of short sums of quadratic characters) and derives it from the short-character bound and from the primitive-character bound.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
variable {F : Type*} [Field F] [Fintype F]

/-- A uniform numerical bound on the actual all-modulus character sums, including
intervals at least as long as the modulus degree. -/
def QuadraticCharacterDecay (F : Type*) [Field F] [Fintype F] (η β C : ℝ) : Prop :=
  ∀ (E : F[X]), E.Monic → Squarefree E →
    ∀ (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
      ∀ (a : F[X]) (t T : ℕ), t ≤ T → η*(E.natDegree : ℝ) ≤ T →
        ‖quadraticShortCharacterSum F E χ a t‖ ≤ C*(Nat.card F : ℝ)^((1-β)*(T : ℝ))

/-- The original short-character interface supplies the numerical callback. -/
theorem quadraticCharacterDecay_of_shortCharacterBound (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β)) :
    QuadraticCharacterDecay F η β (Real.sqrt (Nat.card F)+1) := by
  intro E hE hs χ hχ hne a t T htT hmT
  exact quadratic_short_character_bound_of_le_all hbound hη hη1 hβ hscale
    E hE hs χ hχ hne a t T htT hmT

/-- The primitive premise supplies one numerical constant before all polynomial
and character data, retaining half of the original positive saving. -/
theorem exists_quadraticCharacterDecay_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : 0 < β) (hβhalf : β < 1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β)) :
    ∃ C : ℝ, 0 < C ∧ QuadraticCharacterDecay F η (β/2) C :=
  quadratic_primitive_corollary_with_reserve hA hbound hF hη hη1 hβ hβhalf hscale

end ChowlaAndTwinPrimeOverFqT
