import Mathlib
import LeanEval.Chowla.ChowlaDraft.KloostermanDirichletCharacter
import LeanEval.Chowla.ChowlaDraft.KloostermanFractionalReindex

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Kloosterman sums as Dirichlet coefficients

The complete Kloosterman sum equals (with equal norm) the first coefficient of an even Dirichlet polynomial attached to `kloostermanDirichletChar`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

/-- The local Kloosterman sum is exactly the first coefficient of an even
Dirichlet character, with its trivial factor removed. -/
theorem completeKloostermanSum_eq_dirichlet_coefficient
    (ψ : AddChar K ℂ) (a b : K) :
    completeKloostermanSum ψ b a = ψ (a+b)*
      (1+∑' f : MonicDegree K 1,
        kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f.val)) := by
  rw [tsum_monicDegree_one_eq_sum (fun f : K[X] =>
    kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f))]
  simp_rw [kloostermanDirichletChar_linear]
  exact completeKloostermanSum_fractional ψ a b

/-- The exact character-polynomial reduction introduces no norm loss. -/
theorem norm_completeKloostermanSum_eq_dirichlet_coefficient
    (ψ : AddChar K ℂ) (a b : K) :
    ‖completeKloostermanSum ψ b a‖ =
      ‖1+∑' f : MonicDegree K 1,
        kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f.val)‖ := by
  rw [completeKloostermanSum_eq_dirichlet_coefficient,norm_mul,AddChar.norm_apply,one_mul]

end
end ChowlaAndTwinPrimeOverFqT
