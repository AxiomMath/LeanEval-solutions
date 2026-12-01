module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.SquareRootBallPartition
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Square roots modulo a polynomial in a degree ball

The number of square roots modulo a monic polynomial lying in an affine degree ball is bounded by the divisor count times the half-degree exponential.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] [Finite F]

/-- Square roots modulo a monic polynomial, restricted to an arbitrary affine degree
ball, are bounded by divisor count times the half-degree residual volume. -/
theorem card_squareRoot_ball_le {N : F[X]} (hN : N.Monic)
    (B₀ b : F[X]) (K : ℕ) :
    Nat.card {B : F[X] // (B - b).degree < K ∧ N ∣ B ^ 2 - B₀ ^ 2} ≤
      Nat.card (monicDivisors N) * Nat.card F ^ (K - (N.natDegree + 1) / 2) := by
  classical
  let : Finite (monicDivisors N) := (finite_monicDivisors hN.ne_zero).to_subtype
  apply card_degreeBall_partition_le K ((N.natDegree + 1) / 2) b
    (fun B ↦ N ∣ B ^ 2 - B₀ ^ 2)
    (fun B ↦ squareRootClass hN (B : F[X]) B₀)
    (fun D ↦ lcm (D : F[X]) (N / (D : F[X])))
  · exact squareRootClass_modulus_ne_zero hN
  · intro D
    have h := natDegree_le_two_mul_squareRootClass_modulus hN D
    omega
  · intro D B C hB hC
    have hB' : N ∣ ((B : F[X]) - B₀) * ((B : F[X]) + B₀) := by
      convert B.prop.2 using 1
      ring
    have hC' : N ∣ ((C : F[X]) - B₀) * ((C : F[X]) + B₀) := by
      convert C.prop.2 using 1
      ring
    have he : squareRootClass hN (B : F[X]) B₀ = squareRootClass hN (C : F[X]) B₀ :=
      hB.trans hC.symm
    have hd := squareRootClass_modulus_dvd_sub hN hB' hC' he
    simpa only [hB] using hd

end ChowlaAndTwinPrimeOverFqT
