import Mathlib
import LeanEval.Chowla.ChowlaDraft.DirichletTraceRootNorm
import LeanEval.Chowla.ChowlaDraft.FiniteExtensionDirichletTrace
import LeanEval.Chowla.ChowlaDraft.FiniteExtensionNormPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Dirichlet traces on finite extensions

Evaluating a quotient character on the norm of a linear polynomial gives the exact Dirichlet trace on a finite extension; the extension-field trace bound `PolynomialDirichletExtensionTraceBound` is equivalent to the inverse-root norm bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Evaluating the quotient character on the literal polynomial norm gives the exact
von Mangoldt trace. This is an identity, with no geometric cancellation assumption. -/
theorem finiteExtension_normLinearPolynomial_dirichlet_trace
    (K : Type*) [Field K] [Algebra F K] [Finite K]
    (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    (∑' x : K, χ (AdjoinRoot.mk C (normLinearPolynomial F K x))) =
      ∑' f : MonicDegree F (Module.finrank F K),
        (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
  simpa only [normLinearPolynomial_eq_minpoly_pow] using
    finiteExtension_dirichlet_trace (F := F) (K := K) C χ

/-- The remaining geometric estimate expressed on concrete finite extensions.
A fixed positive multiple of extension degrees suffices. No theorem asserts this input. -/
def PolynomialDirichletExtensionTraceBound : Prop :=
  ∀ C : F[X], C.Monic → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ ≠ 1 →
    ∃ B : ℝ, 0 ≤ B ∧ ∃ k : ℕ, ∃ hk : 0 < k, ∀ n : ℕ, ∀ hn : 0 < n,
      letI : NeZero (k*n) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hn)⟩
      ‖∑' x : FiniteField.Extension F p (k*n),
          χ (AdjoinRoot.mk C (finiteExtensionMinpolyPower F (FiniteField.Extension F p (k*n)) x))‖ ≤
        B*((Nat.card F : ℝ)^((1 : ℝ)/2))^(k*n)

variable {F p}

/-- A genuine uniform extension-field estimate gives the actual Dirichlet inverse-root bound. -/
theorem polynomialDirichletRootNormBound_of_extensionTraceBound
    (htrace : PolynomialDirichletExtensionTraceBound F p) : PolynomialDirichletRootNormBound F := by
  intro C hC χ hχ
  obtain ⟨B,hB,k,hk,hbound⟩ := htrace C hC χ hχ
  apply polynomialDirichlet_inverse_root_norm_of_vonMangoldt_multiples_bound hC hχ hk hB
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro n hn
  let : NeZero (k*n) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hn)⟩
  have h := hbound n hn
  have he := finiteExtension_dirichlet_trace (F := F) (K := FiniteField.Extension F p (k*n)) C χ
  change (∑' x : FiniteField.Extension F p (k*n),
    χ (AdjoinRoot.mk C (finiteExtensionMinpolyPower F (FiniteField.Extension F p (k*n)) x))) = _ at he
  rw [he,FiniteField.finrank_extension] at h
  exact h

/-- Conversely RH bounds the concrete extension-field trace, with B=deg C−1 and k=1. -/
theorem polynomialDirichletExtensionTraceBound_of_rootNormBound
    (hroot : PolynomialDirichletRootNormBound F) : PolynomialDirichletExtensionTraceBound F p := by
  intro C hC χ hχ
  refine ⟨(C.natDegree-1 : ℕ),Nat.cast_nonneg _,1,by omega,?_⟩
  intro n hn
  let : NeZero (1*n) := ⟨by omega⟩
  have he := finiteExtension_dirichlet_trace (F := F) (K := FiniteField.Extension F p (1*n)) C χ
  change (∑' x : FiniteField.Extension F p (1*n),
    χ (AdjoinRoot.mk C (finiteExtensionMinpolyPower F (FiniteField.Extension F p (1*n)) x))) = _ at he
  rw [he,FiniteField.finrank_extension]
  exact polynomialDirichlet_vonMangoldt_bound_of_inverse_root_norm hC hχ
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hroot C hC χ hχ) _ (by omega)

end
end ChowlaAndTwinPrimeOverFqT
