import Mathlib
import LeanEval.Chowla.ChowlaDraft.KloostermanRootNormBound
import LeanEval.Chowla.ChowlaDraft.SquarefreeDirichletRootNormBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Cancellation for reciprocal Möbius sums

Defines `polynomialCorrectedReciprocalMobiusBound`, the power-saving bound for corrected Möbius sums twisted by an additive character of the reciprocal.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

/-- The corrected reciprocal Möbius estimate follows from the actual proved
Kloosterman Weil and squarefree Dirichlet root bounds. -/
theorem polynomialCorrectedReciprocalMobiusBound (F : Type*) [Field F] [Finite F]
    (hq : 128≤(Nat.card F : ℝ)) : CorrectedReciprocalMobiusBound F :=
  corrected_reciprocal_bound_of_weil_and_squarefree_rootNormBound
    (polynomialKloostermanWeil F) (polynomialSquarefreeDirichletRootNormBound F) hq

end ChowlaAndTwinPrimeOverFqT
