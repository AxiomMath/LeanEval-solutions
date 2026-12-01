import Mathlib
import LeanEval.Chowla.ChallengeDeps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Definitions for the benchmark statements

Benchmark-faithful definitions: `twinCount`, the degree-indexed count of twin primes with the prime convention of the benchmark, and `degreeCorrelation`, the exact-degree polynomial Möbius correlation.
-/

section

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT UniqueFactorizationMonoid
open scoped Polynomial

variable {F : Type*} [Field F]

/-- Degree-indexed count with exactly the prime convention of the benchmark. -/
noncomputable def twinCount (d : ℕ) (h : F[X]) : ℕ :=
  Set.ncard {f : F[X] | f.natDegree = d ∧ f ∈ primes F ∧ f + h ∈ primes F}

/-- The exact-degree polynomial Möbius correlation. -/
noncomputable def degreeCorrelation {k : ℕ} (h : Fin k → F[X]) (d : ℕ) : ℤ :=
  ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, ∏ i, moebius ((f : F[X]) + h i)

end Submission.ChowlaAndTwinPrimeOverFqT
