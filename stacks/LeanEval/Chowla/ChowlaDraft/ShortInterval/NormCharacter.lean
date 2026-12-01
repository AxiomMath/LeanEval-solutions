module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PrimitiveQuadraticCharacter
public import LeanEval.Chowla.ChowlaDraft.NormResultant
public import LeanEval.Chowla.ChowlaDraft.ShortCharacterSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A primitive quadratic character is the quadratic character of the norm

For a monic squarefree `E` over a finite field `F` of odd characteristic, every quadratic character of
`F[X] ⧸ (E)` that is nontrivial at each prime factor of `E` is `f ↦ quadraticChar F (Algebra.norm F f)`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- **A primitive quadratic character modulo a squarefree `E` is the quadratic character of the
norm** of `F[X] ⧸ (E)` over `F`. -/
theorem primitive_quadratic_eq_quadraticChar_norm (hF : ringChar F ≠ 2) {E : F[X]}
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (hprimitive : SquarefreeQuotientPrimitive hE hs χ) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {E}) f) =
      quadraticChar F (Algebra.norm F (Ideal.Quotient.mk (Ideal.span {E}) f)) := by
  rw [primitive_quadratic_eq_quotientJacobi hF hE hs hχ hprimitive, quotientJacobi_mk]
  exact congrArg (quadraticChar F) (AdjoinRoot.norm_mk_eq_resultant hE f).symm

/-- The short character sum of a primitive quadratic character is a sum of `quadraticChar` of norms. -/
theorem quadraticShortCharacterSum_eq_tsum_quadraticChar_norm (hF : ringChar F ≠ 2) {E : F[X]}
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (hprimitive : SquarefreeQuotientPrimitive hE hs χ) (a : F[X]) (t : ℕ) :
    quadraticShortCharacterSum F E χ a t =
      ∑' s : Polynomial.degreeLT F t,
        quadraticChar F (Algebra.norm F (Ideal.Quotient.mk (Ideal.span {E}) (a + s.val))) := by
  unfold quadraticShortCharacterSum
  exact tsum_congr fun s => primitive_quadratic_eq_quadraticChar_norm hF hE hs hχ hprimitive _

end ChowlaAndTwinPrimeOverFqT
