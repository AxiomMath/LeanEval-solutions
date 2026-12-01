import Mathlib
import LeanEval.Chowla.ChowlaDraft.ChowlaInterface
import LeanEval.Chowla.ChowlaDraft.FixedAffineChowla

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Chowla from the primitive character bound

Deduces little-o decay of degree correlations of the Möbius function, the bounded Chowla statement, and Theorem 1.3 from the primitive-case bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial UniqueFactorizationMonoid Filter
open scoped Asymptotics

section Generic
variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Fixed-shift degree cancellation follows from the literal primitive character
estimate under the exact strict Chowla field-size condition. -/
theorem degreeCorrelation_isLittleO_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hp : Odd p) {k : ℕ} (hk : 1 ≤ k)
    (hq : (p : ℝ)^2*(k : ℝ)^2*(Real.exp 1)^2 < (Nat.card F : ℝ))
    (h : Fin k → F[X]) (hh : Function.Injective h) :
    Submission.ChowlaAndTwinPrimeOverFqT.degreeCorrelation h =o[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  apply degreeCorrelation_isLittleO_of_fixed_affine h hh
  intro P hP _ a ha hcop hinj
  exact affineDegreeCorrelation_isLittleO_of_primitive hA hbound hp hk hq P hP a ha hcop hinj

/-- The actual frozen monic norm cutoff is reached conditionally on the primitive
estimate, with no change to the strict field-size threshold. -/
theorem monicBounded_chowla_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hp : Odd p) {k : ℕ} (hk : 1 ≤ k)
    (hq : (p : ℝ)^2*(k : ℝ)^2*(Real.exp 1)^2 < (Nat.card F : ℝ))
    (h : Fin k → F[X]) (hh : Function.Injective h) :
    (fun X : ℝ => ∑' f : monicBounded F X, ∏ i, moebius (f+h i)) =o[atTop] id := by
  apply Submission.ChowlaAndTwinPrimeOverFqT.monicBounded_isLittleO_of_degree
    (fun f => ∏ i, moebius (f+h i))
  exact degreeCorrelation_isLittleO_of_primitive hA hbound hp hk hq h hh
end Generic

section Galois
variable {p n : ℕ} [Fact p.Prime]
noncomputable local instance : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- The precise benchmark Theorem 1.3 conclusion, conditional only on the literal
primitive short-character estimate. The benchmark theorem itself is not changed. -/
theorem theorem_1_3_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound (GaloisField p n) A)
    (hp : Odd p) (k : ℕ) (hk : k ≥ 1)
    (hq : (p^n : ℕ) > p^2*k^2*(Real.exp 1)^2)
    (h : Fin k → (GaloisField p n)[X]) (hh : Function.Injective h) :
    (fun X : ℝ => ∑' f : monicBounded (GaloisField p n) X,
      ∏ i, moebius (f+h i)) =o[atTop] id := by
  have hqone : 1 < p^n :=
    Submission.ChowlaAndTwinPrimeOverFqT.one_lt_fieldSize_of_chowla k hk
      (by simpa only [Nat.cast_pow] using hq)
  apply monicBounded_chowla_of_primitive hA hbound hp hk _ h hh
  simpa only [Submission.ChowlaAndTwinPrimeOverFqT.card_galoisField_of_one_lt hqone,
    Nat.cast_pow] using hq
end Galois
end
end ChowlaAndTwinPrimeOverFqT
