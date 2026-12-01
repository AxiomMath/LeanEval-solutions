import Mathlib
import LeanEval.Chowla.ChowlaDraft.SquarefreeNormTraceBound
import LeanEval.Chowla.ChowlaDraft.SquarefreeRootFromNormTrace

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Squarefree Dirichlet inverse roots

Unconditional square-root norm bound for the inverse roots of nonprincipal squarefree polynomial Dirichlet L-functions, deduced from the norm-polynomial trace estimate.
-/

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- Actual squarefree norm-polynomial traces supply the precise eventual-trace input. -/
theorem squarefreeNormTraceEstimate (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] : SquarefreeNormTraceEstimate F p := by
  intro E _ _ _ _ C hC hsC χ hχ r hsplit horder hcard hr
  exact norm_squarefree_normPolynomial_sum_le F E C hC hsC χ hχ p r hsplit horder hcard hr

/-- Every nonprincipal squarefree polynomial Dirichlet inverse root has norm at most sqrt(card F). -/
theorem polynomialSquarefreeDirichletRootNormBound (F : Type*) [Field F] [Finite F] :
    PolynomialSquarefreeDirichletRootNormBound F := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact squarefreeDirichletRootNormBound_of_normTraceEstimate F p (squarefreeNormTraceEstimate F p)

end
end ChowlaAndTwinPrimeOverFqT
