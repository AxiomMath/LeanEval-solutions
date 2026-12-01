import Mathlib
import LeanEval.Chowla.ChowlaDraft.ChowlaInterface
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.ShiftNormalization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Chowla for a single shift

The Chowla statement for a single shift `h`: for large `d` the Möbius sum `∑ μ(f + h)` over monic `f` of degree `d` vanishes exactly (`single_shift_degree_eventually_zero`), deduced from the shift normalization and the Möbius degree sum.
-/

section

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT UniqueFactorizationMonoid Filter
open scoped Polynomial Asymptotics

variable {F : Type*} [Field F] [Finite F]

/-- Every single fixed shift has exact-degree Möbius cancellation in large degree. -/
lemma single_shift_degree_eventually_zero (h : F[X]) :
    (fun d : ℕ => ∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
      moebius ((f : F[X])+h)) =ᶠ[atTop] (fun _ => (0 : ℤ)) := by
  filter_upwards [eventually_gt_atTop h.natDegree, eventually_ge_atTop (2 : ℕ)] with d hd hd2
  have hdeg : h.degree < d :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hd)
  rw [tsum_monicDegree_translate d h hdeg moebius]
  change moebiusDegreeSum F d = 0
  rw [moebiusDegreeSum_eq]
  simp only [show d ≠ 0 by omega, show d ≠ 1 by omega, ite_false]

/-- The one-shift Chowla estimate holds over every finite field. -/
theorem single_shift_chowla (h : F[X]) :
    (fun X : ℝ => ∑' f : monicBounded F X, moebius ((f : F[X])+h))
      =o[atTop] id := by
  apply monicBounded_isLittleO_of_degree (fun f => moebius (f+h))
  have hz := Asymptotics.isLittleO_zero (E' := ℤ)
    (fun d : ℕ => (Nat.card F : ℝ)^d) atTop
  exact hz.congr' (single_shift_degree_eventually_zero h).symm Filter.EventuallyEq.rfl

end Submission.ChowlaAndTwinPrimeOverFqT
