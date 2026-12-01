import Mathlib
import LeanEval.Chowla.ChowlaDraft.LargeConductorReciprocal
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletRHBridge

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Squarefree Dirichlet root bounds and reciprocal estimates

The statement `PolynomialSquarefreeDirichletRootNormBound` for squarefree moduli and its consequences: the admissible-family Möbius estimate and the small-conductor and corrected reciprocal bounds.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
variable (F : Type*) [Field F] [Finite F]

/-- Only squarefree moduli occur in the small-conductor Dirichlet input.
This definition records an explicit root-bound hypothesis, not its existence. -/
def PolynomialSquarefreeDirichletRootNormBound : Prop :=
  ∀ C : F[X], C.Monic → Squarefree C → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 →
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots,
      ‖z⁻¹‖ ≤ (Nat.card F : ℝ)^((1 : ℝ)/2)

variable {F}

omit [Finite F] in
/-- General root bounds specialize to the squarefree family. -/
theorem PolynomialDirichletRootNormBound.squarefree
    (hroot : PolynomialDirichletRootNormBound F) : PolynomialSquarefreeDirichletRootNormBound F :=
  fun C hC _hsC => hroot C hC

/-- Actual squarefree L-root bounds supply the admissible-family Möbius estimate. -/
theorem polynomialSquarefreeDirichletMobiusRH_of_rootNormBound
    (hroot : PolynomialSquarefreeDirichletRootNormBound F) :
    PolynomialDirichletMobiusRHOn F Squarefree :=
  polynomialDirichletMobiusRHOn_of_rootNormBoundOn Squarefree hroot

/-- Squarefree root bounds suffice for the precise small-conductor reciprocal input. -/
theorem small_conductor_reciprocal_bound_of_squarefree_rootNormBound
    (hroot : PolynomialSquarefreeDirichletRootNormBound F) (hq : 128≤(Nat.card F : ℝ)) :
    SmallConductorReciprocalBound F :=
  small_conductor_reciprocal_bound_on Squarefree
    (polynomialSquarefreeDirichletMobiusRH_of_rootNormBound hroot) hq

/-- The same corrected reciprocal estimate requires squarefree base-field L-root bounds
and the explicit local Kloosterman input, with the original constants and support. -/
theorem corrected_reciprocal_bound_of_weil_and_squarefree_rootNormBound
    (hWeil : PolynomialKloostermanWeil F)
    (hroot : PolynomialSquarefreeDirichletRootNormBound F) (hq : 128≤(Nat.card F : ℝ)) :
    CorrectedReciprocalMobiusBound F :=
  corrected_reciprocal_bound_of_small_and_large_conductor
    (small_conductor_reciprocal_bound_of_squarefree_rootNormBound hroot hq)
    (large_conductor_reciprocal_bound hWeil)

end ChowlaAndTwinPrimeOverFqT
