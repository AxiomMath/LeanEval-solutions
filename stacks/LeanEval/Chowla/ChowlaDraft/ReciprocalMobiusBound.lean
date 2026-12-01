import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The corrected reciprocal Möbius bound

States `CorrectedReciprocalMobiusBound`, the power-saving estimate for Möbius sums twisted by reciprocals, as a proposition to be proved/assumed.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open UniqueFactorizationMonoid
open scoped Polynomial BigOperators
variable (F : Type*) [Field F]

/-- Explicit reciprocal analytic input in the corrected range. All additive
characters, including the trivial character, remain quantified. -/
def CorrectedReciprocalMobiusBound [Finite F] : Prop :=
  ∀ θ : ℝ, 0<θ → ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ k : ℕ,
    13*k≤14*M.natDegree → ∀ ψ : AddChar (AdjoinRoot M) ℂ,
      ‖∑' A : {A : MonicDegree F k // IsCoprime A.val M},
        (moebius A.val.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk M A.val.val))‖ ≤
          C*(Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(k : ℝ)/32)

end ChowlaAndTwinPrimeOverFqT
