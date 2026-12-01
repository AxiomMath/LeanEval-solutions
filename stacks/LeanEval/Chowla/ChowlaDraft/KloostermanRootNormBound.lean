import Mathlib
import LeanEval.Chowla.ChowlaDraft.KloostermanAffinePointBound
import LeanEval.Chowla.ChowlaDraft.KloostermanRootFromAffineCounts

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Unconditional Kloosterman root-norm bound

Discharges the affine-count hypothesis via the injection into rational places, giving the unconditional Weil bound `completeKloostermanSum_weil`, `finiteFieldKloostermanWeil` and `polynomialKloostermanWeil`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- The actual affine count premise is discharged by the actual rational-place injection. -/
theorem kloostermanAffineSquareCount (p : ℕ) [Fact p.Prime] :
    KloostermanAffineSquareCount p := by
  intro k _ _ _ n a b c ha hcard hr
  let : NeZero a := ⟨ha⟩
  exact kloostermanAffinePoint_card_le p n a b c (by simpa only [pow_two] using hcard) hr

/-- The genuine Kloosterman Dirichlet inverse roots satisfy the square-root bound. -/
theorem kloostermanDirichletRootNormBound (F : Type*) [Field F] [Finite F] :
    KloostermanDirichletRootNormBound F := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact kloostermanDirichletRootNormBound_of_affine_square_counts p F
    (kloostermanAffineSquareCount p)

/-- The exact local inverse-root premise needed by polynomial reciprocal sums. -/
theorem polynomialResidueKloostermanRootNormBound (F : Type*) [Field F] [Finite F] :
    PolynomialResidueKloostermanRootNormBound F := by
  intro P _ hiP
  let : Fact (Irreducible P) := ⟨hiP⟩
  let : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hiP.ne_zero
  exact kloostermanDirichletRootNormBound (AdjoinRoot P)

/-- The complete sum has the classical bound whenever at least one coefficient is nonzero. -/
theorem completeKloostermanSum_weil
    {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (a b : F) (hab : a≠0 ∨ b≠0) :
    ‖completeKloostermanSum ψ a b‖ ≤ 2*Real.sqrt (Nat.card F : ℝ) := by
  have hright (u v : F) (hv : v≠0) :
      ‖completeKloostermanSum ψ u v‖ ≤ 2*Real.sqrt (Nat.card F : ℝ) := by
    rw [norm_completeKloostermanSum_eq_dirichlet_coefficient ψ v u]
    apply norm_one_add_linear_sum_le_two_sqrt_of_degree_four
      (kloostermanDirichletModulus_monic F) (kloostermanDirichletModulus_natDegree F)
      (kloostermanDirichletChar_ne_one ψ hψ v u hv) (kloostermanDirichletChar_even ψ v u)
    intro z hz
    simpa only [Real.sqrt_eq_rpow] using kloostermanDirichletRootNormBound F ψ hψ v u hv z hz
  rcases hab with ha|hb
  · rw [completeKloostermanSum_comm ψ a b]
    exact hright b a ha
  · exact hright a b hb

/-- Unconditional complete Kloosterman cancellation over finite fields. -/
theorem finiteFieldKloostermanWeil (F : Type*) [Field F] [Fintype F] :
    FiniteFieldKloostermanWeilBound F :=
  finiteFieldKloostermanWeil_of_specificRootNormBound (kloostermanDirichletRootNormBound F)

/-- Unconditional complete Kloosterman cancellation over every polynomial residue field. -/
theorem polynomialKloostermanWeil (F : Type*) [Field F] [Finite F] :
    PolynomialKloostermanWeil F :=
  polynomialKloostermanWeil_of_residue_specificRootNormBound (polynomialResidueKloostermanRootNormBound F)
end
end ChowlaAndTwinPrimeOverFqT
