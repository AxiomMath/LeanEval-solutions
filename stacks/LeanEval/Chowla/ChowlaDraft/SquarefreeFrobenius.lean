module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Frobenius on squarefree polynomial quotients

A squarefree modulus gives a reduced quotient, which is finite over a finite
field. The power map is bijective even for a unit modulus: that quotient is a
subsingleton and is handled separately from the characteristic instance.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {F : Type*} [Field F]

/-- A quotient by a squarefree polynomial is reduced. -/
theorem isReduced_quotient_span_squarefree {M : F[X]} (hM : Squarefree M) :
    IsReduced (F[X] ⧸ Ideal.span {M}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp hM.isRadical)

/-- A nonzero polynomial over a finite field has a finite quotient. -/
theorem finite_quotient_span_polynomial [Finite F] {M : F[X]} (hM : M ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {M}) := by
  let : Module.Finite F (F[X] ⧸ Ideal.span {M}) := (AdjoinRoot.powerBasis hM).finite
  exact Module.finite_of_finite F

/-- Frobenius is bijective modulo every squarefree polynomial, including units. -/
theorem bijective_pow_quotient_span_squarefree [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {M : F[X]} (hM : Squarefree M) :
    Function.Bijective (fun x : F[X] ⧸ Ideal.span {M} ↦ x ^ p) := by
  let Q := F[X] ⧸ Ideal.span {M}
  rcases subsingleton_or_nontrivial Q with hQ | hQ
  · let := hQ
    exact Function.bijective_of_subsingleton _
  · let := hQ
    let : CharP Q p := (Algebra.charP_iff F Q p).mp inferInstance
    let : Finite Q := finite_quotient_span_polynomial hM.ne_zero
    let : IsReduced Q := isReduced_quotient_span_squarefree hM
    exact PerfectRing.bijective_frobenius

end ChowlaAndTwinPrimeOverFqT
