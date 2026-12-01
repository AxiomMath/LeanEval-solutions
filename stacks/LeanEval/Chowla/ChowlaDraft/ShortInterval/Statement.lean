
import Mathlib
import LeanEval.Chowla.ChowlaDraft.QuadraticPrimitiveBoundAdapter
import LeanEval.Chowla.ChowlaDraft.ShortInterval.Assembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The short-interval bound for quadratic characters (Sawin–Shusterman, Theorem 2.1)

W. Sawin and M. Shusterman, *On the Chowla and twin primes conjectures over `𝔽_q[T]`*,
Ann. of Math. 196 (2022), Theorem 2.1: for a squarefree monic `g ∈ 𝔽_q[T]` of degree `m`, a nontrivial
character `χ` of `(𝔽_q[T]/g)ˣ`, `f ∈ 𝔽_q[T]` and `t ≤ m`,
`|∑_{deg h < t} χ(f + h)| ≤ (q^{1/2} + 1) · binom(m - 1, t) · q^{t/2}`.
Our proof (BLUEPRINT-SS21.md) loses a factor 2, which is harmless: the reduction accepts any constant.

We state it for quadratic (`ℤ`-valued) characters, which is all the reduction in `ChowlaDraft` uses, and derive
the interface `PrimitiveQuadraticShortBound F (2(√q + 1))` consumed by `theorem_1_1_of_primitive` and
`theorem_1_3_of_primitive`. The proof is the geometric heart of the paper (étale cohomology, Deligne's
Weil II bound); see `BLUEPRINT.md`, node `SS21`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- **Sawin–Shusterman, Theorem 2.1** for primitive quadratic characters: short-interval sums of a primitive
quadratic character modulo a squarefree monic polynomial `E` of degree `m` over a finite field of odd characteristic with
`q` elements are bounded by `2 (√q + 1) · binom(m - 1, t) · q^{t/2}` (the paper has `√q + 1`). -/
theorem quadraticShortCharacterSum_le (hF : ringChar F ≠ 2) {E : F[X]} (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (hprim : SquarefreeQuotientPrimitive hE hs χ) (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      2 * (Real.sqrt (Nat.card F) + 1) * ((E.natDegree - 1).choose t : ℝ) *
        (Nat.card F : ℝ) ^ ((t : ℝ) / 2) :=
  quadraticShortCharacterSum_le_aux hF hE hs χ hχ hne hprim a t ht

/-- The interface `PrimitiveQuadraticShortBound` of the reduction holds with the constant `2√q + 2`. -/
theorem primitiveQuadraticShortBound (hF : ringChar F ≠ 2) :
    PrimitiveQuadraticShortBound F (2 * (Real.sqrt (Nat.card F) + 1)) := by
  intro C hC hsC χ hχ hne hprim a u hu
  exact quadraticShortCharacterSum_le F hF hC hsC χ hχ hne hprim a u hu

end ChowlaAndTwinPrimeOverFqT
