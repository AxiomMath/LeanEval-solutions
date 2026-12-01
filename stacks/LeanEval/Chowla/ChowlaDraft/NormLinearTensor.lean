module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteExtensionNormPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Norm of linear polynomials in tensor products

Evaluation and image formulas for the norm of a linear polynomial in the tensor product `E ⊗ A`, used to compute norms of `T - x` in extension rings.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial Module
open scoped TensorProduct
noncomputable section

variable (F E A : Type*) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [CommRing A] [Algebra F A]

/-- The polynomial norm of a linear factor evaluates to the relative norm after base change. -/
theorem normLinearPolynomial_eval₂_tensor (x : E) (a : A) :
    (normLinearPolynomial F E x).eval₂ (algebraMap F A) a =
      Algebra.norm A (algebraMap A (A ⊗[F] E) a - 1 ⊗ₜ[F] x) := by
  rw [← Polynomial.eval_map, normLinearPolynomial,
    ← LinearMap.charpoly_baseChange, Algebra.baseChange_lmul,
    LinearMap.eval_charpoly, Algebra.norm_apply,
    map_sub (Algebra.lmul A (A ⊗[F] E)), AlgHom.commutes]

/-- At the universal root, the relative tensor norm is the residue of the norm polynomial. -/
theorem normLinearPolynomial_mk_tensor (C : F[X]) (x : E) :
    AdjoinRoot.mk C (normLinearPolynomial F E x) =
      Algebra.norm (AdjoinRoot C)
        (algebraMap (AdjoinRoot C) ((AdjoinRoot C) ⊗[F] E) (AdjoinRoot.root C) -
          1 ⊗ₜ[F] x) := by
  simpa only [← Polynomial.aeval_def, AdjoinRoot.aeval_eq] using
    normLinearPolynomial_eval₂_tensor F E (AdjoinRoot C) x (AdjoinRoot.root C)

end
end ChowlaAndTwinPrimeOverFqT
