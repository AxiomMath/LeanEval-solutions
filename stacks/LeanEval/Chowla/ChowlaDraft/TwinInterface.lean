import Mathlib
import LeanEval.Chowla.ChallengeDeps
import LeanEval.Chowla.ChowlaDraft.Definitions
import LeanEval.Chowla.ChowlaDraft.FieldSize
import LeanEval.Chowla.ChowlaDraft.FiniteCounting
import LeanEval.Chowla.ChowlaDraft.PowersReindex

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Twin-prime interface

Basic norm and counting facts (`‖f‖ = q^deg f`, `twinCount` as a norm count) and the deduction of the twin-prime endpoint from its exact-degree estimate, with saving chosen before the nonzero shift.
-/

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT Submonoid
open scoped Polynomial Asymptotics

variable {F : Type*} [Field F] [Finite F]

/-- The norm of a nonzero polynomial is the field size raised to its degree. -/
lemma norm_eq_natCard_pow {f : F[X]} (hf : f ≠ 0) :
    ‖f‖ = (Nat.card F : ℝ)^f.natDegree := by
  change ((Ideal.span {f}).cardQuot : ℝ) = _
  rw [cardQuot_span_eq_pow_natDegree hf, Nat.cast_pow]

/-- The norm of a nonzero polynomial equals `q^d` exactly when its degree is `d`. -/
lemma norm_eq_natCard_pow_iff {f : F[X]} (hf : f ≠ 0) (d : ℕ) :
    ‖f‖ = (Nat.card F : ℝ)^d ↔ f.natDegree = d := by
  rw [norm_eq_natCard_pow hf]
  have hF : 1 < Nat.card F := by
    let := Fintype.ofFinite F
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F))
  exact (pow_right_strictMono₀ (by exact_mod_cast hF : (1 : ℝ) < Nat.card F)).injective.eq_iff

/-- The twin count in degree `d` equals the number of polynomials of norm `q^d` such that `f` and `f + h` are both prime. -/
lemma twinCount_eq_norm_count (d : ℕ) (h : F[X]) :
    twinCount d h = Set.ncard {f : F[X] |
      ‖f‖ = (Nat.card F : ℝ)^d ∧ f ∈ primes F ∧ f + h ∈ primes F} := by
  unfold twinCount
  congr 1
  ext f
  constructor
  · rintro ⟨hd, hf, hfh⟩
    exact ⟨(norm_eq_natCard_pow_iff hf.1.ne_zero d).mpr hd, hf, hfh⟩
  · rintro ⟨hd, hf, hfh⟩
    exact ⟨(norm_eq_natCard_pow_iff hf.1.ne_zero d).mp hd, hf, hfh⟩

variable {p n : ℕ} [Fact p.Prime]

/-- The frozen twin-prime endpoint follows from its exact-degree estimate.
The saving exponent is chosen before the arbitrary nonzero shift. -/
theorem twinPrime_of_degree_estimate (hq : 1 < p^n)
    (hdegree : ∃ ε > (0 : ℝ), ∀ h : (GaloisField p n)[X], h ≠ 0 →
      (fun d : ℕ => (twinCount d h : ℝ) -
        𝔖_q h * ((p^n : ℕ) : ℝ)^d / (d : ℝ)^2) =O[Filter.atTop]
          (fun d : ℕ => (((p^n : ℕ) : ℝ)^d) ^ (1-ε))) :
    ∃ ε > (0 : ℝ), ∀ h ≠ 0,
      (fun X : powers (p^n) =>
        Set.ncard {f | ‖f‖ = X ∧ f ∈ primes (GaloisField p n) ∧
          f+h ∈ primes (GaloisField p n)} -
        𝔖_q h * X / Real.logb (p^n) X ^ 2) =O[Filter.atTop]
          (fun X : powers (p^n) => (X : ℝ)^(1-ε)) := by
  obtain ⟨ε, hε, hest⟩ := hdegree
  refine ⟨ε, hε, ?_⟩
  intro h hh
  rw [← Nat.cast_pow, isBigO_powers_error_iff hq]
  have hc := card_galoisField_of_one_lt hq
  simpa only [twinCount_eq_norm_count, hc, Submonoid.pow_coe, Nat.cast_pow] using hest h hh

end Submission.ChowlaAndTwinPrimeOverFqT
