import Mathlib
import LeanEval.Chowla.ChowlaDraft.EvenDirichletPolynomial
import LeanEval.Chowla.ChowlaDraft.KloostermanDirichletReduction
import LeanEval.Chowla.ChowlaDraft.LargeConductorReciprocal
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletRHBridge

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Kloosterman bounds from Dirichlet root-norm bounds

Reduces the finite-field Kloosterman–Weil bound and the corrected reciprocal estimate to the Dirichlet inverse-root norm bound for the explicit degree-four characters.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial BigOperators Classical
noncomputable section

/-- The finite-field Kloosterman–Weil inequality follows from Dirichlet-L root
bounds over that field, using a degree-four even character. -/
theorem finiteFieldKloostermanWeil_of_dirichletRootNormBound
    {K : Type*} [Field K] [Fintype K] (hroot : PolynomialDirichletRootNormBound K) :
    FiniteFieldKloostermanWeilBound K := by
  intro ψ hψ a b _ha hb
  rw [norm_completeKloostermanSum_eq_dirichlet_coefficient ψ b a]
  have hm := kloostermanDirichletModulus_monic (K := K)
  have hn := kloostermanDirichletChar_ne_one ψ hψ b a hb
  apply norm_one_add_linear_sum_le_two_sqrt_of_degree_four hm
    (kloostermanDirichletModulus_natDegree (K := K)) hn
    (kloostermanDirichletChar_even ψ b a)
  intro z hz
  simpa only [Real.sqrt_eq_rpow] using
    hroot _ hm (kloostermanDirichletChar ψ b a) hn z hz

variable (F : Type*) [Field F] [Finite F]

/-- The same geometric root theorem is needed over each polynomial residue field.
This explicit hypothesis is not inferred from the base-field root theorem. -/
def PolynomialResidueDirichletRootNormBound : Prop :=
  ∀ P : F[X], P.Monic → ∀ hP : Irreducible P,
    letI : Fact (Irreducible P) := ⟨hP⟩
    letI : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hP.ne_zero
    PolynomialDirichletRootNormBound (AdjoinRoot P)

variable {F}

/-- Residue-field Dirichlet RH supplies every local Weil input in the conductor argument. -/
theorem polynomialKloostermanWeil_of_residue_rootNormBound
    (hroot : PolynomialResidueDirichletRootNormBound F) : PolynomialKloostermanWeil F := by
  intro P hP hiP
  let : Fact (Irreducible P) := ⟨hiP⟩
  let : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hiP.ne_zero
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  exact finiteFieldKloostermanWeil_of_dirichletRootNormBound (hroot P hP hiP)

/-- The full corrected reciprocal estimate now requires only the same root-norm
input over the base field and its residue fields. -/
theorem corrected_reciprocal_bound_of_rootNormBounds
    (hbase : PolynomialDirichletRootNormBound F)
    (hres : PolynomialResidueDirichletRootNormBound F) (hq : 128≤(Nat.card F : ℝ)) :
    CorrectedReciprocalMobiusBound F :=
  corrected_reciprocal_bound_of_weil_and_RH
    (polynomialKloostermanWeil_of_residue_rootNormBound hres)
    (polynomialDirichletMobiusRH_of_rootNormBound hbase) hq

end
end ChowlaAndTwinPrimeOverFqT
