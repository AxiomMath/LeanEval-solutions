import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletMobius
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletPolynomial
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletSeries
import LeanEval.Chowla.ChowlaDraft.ReciprocalRootCoefficients

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bridge from root norm bounds to Möbius RH

Defines `PolynomialDirichletRootNormBound` (all inverse roots of the Dirichlet L-function have norm at most `√q`) and shows it implies `PolynomialDirichletMobiusRH`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F]

/-- The remaining geometric RH input is a bound on the inverse of every actual
root of the nonprincipal polynomial L-function. Polynomiality and factorization
are established independently; this definition does not assert the bound. -/
def PolynomialDirichletRootNormBound : Prop :=
  ∀ C : F[X], C.Monic → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 →
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots,
      ‖z⁻¹‖ ≤ (Nat.card F : ℝ)^((1 : ℝ)/2)

variable {F}

/-- Actual L-polynomial root bounds imply the exact Möbius coefficient estimate
used by small-conductor Fourier analysis. All other inputs are proved algebra. -/
theorem polynomialDirichletMobiusRHOn_of_rootNormBoundOn (A : F[X] → Prop)
    (hroot : ∀ C : F[X], C.Monic → A C → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 →
      ∀ z ∈ (polynomialDirichletPolynomial C χ).roots,
        ‖z⁻¹‖ ≤ (Nat.card F : ℝ)^((1 : ℝ)/2)) : PolynomialDirichletMobiusRHOn F A := by
  intro C hC hAC χ hχ j
  obtain ⟨r,hr,a,hfac,ha⟩ := polynomialDirichletPolynomial_factorization_of_root_bound hC hχ
    (hroot C hC hAC χ hχ)
  have hc := natDegree_pos_of_nonprincipal_mulChar hC hχ
  have hL : polynomialDirichletSeries C χ =
      ∏ i, (1-PowerSeries.C (a i)*PowerSeries.X) := by
    rw [polynomialDirichletSeries_eq_polynomial hC hχ]
    have h := congrArg Polynomial.coeToPowerSeries.ringHom hfac
    simpa using h
  have h := norm_coeff_of_dirichlet_root_bound (by omega : r< C.natDegree) a
    (polynomialDirichletSeries C χ) (polynomialMobiusDirichletSeries C χ)
    hL (polynomialMobiusDirichletSeries_mul C χ) (Nat.cast_nonneg (Nat.card F)) ha j
  simpa only [coeff_polynomialMobiusDirichletSeries] using h

/-- The original unrestricted root-to-coefficient interface. -/
theorem polynomialDirichletMobiusRH_of_rootNormBound
    (hroot : PolynomialDirichletRootNormBound F) : PolynomialDirichletMobiusRH F := by
  intro C hC
  exact polynomialDirichletMobiusRHOn_of_rootNormBoundOn (fun _ : F[X] => True)
    (fun C hC _ => hroot C hC) C hC trivial

end
end ChowlaAndTwinPrimeOverFqT
