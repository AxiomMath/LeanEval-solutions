module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

public section

/-!
# Reindexing between degrees and powers of q

Transfers little-o/big-O statements between sequences indexed by degree `d` and by the powers `q^d` via the order isomorphism `degreePowersOrderIso`.
-/

namespace Submission.ChowlaAndTwinPrimeOverFqT

open Filter Submonoid
open scoped Asymptotics

/-- The order isomorphism `d ↦ q^d` from `ℕ` to the powers of `q`. -/
@[expose] noncomputable def degreePowersOrderIso (q : ℕ) (hq : 1 < q) : ℕ ≃o powers q :=
  StrictMono.orderIsoOfSurjective (Submonoid.pow q)
    (fun _ _ h => (pow_right_strictMono₀ hq) h)
    (by
      rintro ⟨x, hx⟩
      obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff x q).mp hx
      exact ⟨d, Subtype.ext hd⟩)

/-- Evaluation of `degreePowersOrderIso` is `d ↦ q^d`. -/
@[simp] lemma degreePowersOrderIso_apply (q : ℕ) (hq : 1 < q) (d : ℕ) :
    degreePowersOrderIso q hq d = Submonoid.pow q d := rfl

/-- `f = O(g)` along the powers of `q` iff it holds along degrees after reindexing by `d ↦ q^d`. -/
lemma isBigO_powers_iff {q : ℕ} (hq : 1 < q) (f g : powers q → ℝ) :
    f =O[atTop] g ↔
      (fun d : ℕ => f (Submonoid.pow q d)) =O[atTop]
        (fun d : ℕ => g (Submonoid.pow q d)) := by
  rw [← (degreePowersOrderIso q hq).map_atTop, Asymptotics.isBigO_map]
  rfl

/-- `log_q (q^d) = d`. -/
lemma logb_nat_pow {q : ℕ} (hq : 1 < q) (d : ℕ) :
    Real.logb (q : ℝ) ((q : ℝ)^d) = d := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast hq), mul_one]

/-- Transfer of an error-term big-O statement between indexing by powers of `q` and by degrees. -/
lemma isBigO_powers_error_iff {q : ℕ} (hq : 1 < q)
    (A : powers q → ℝ) (S ε : ℝ) :
    (fun X : powers q => A X - S * (X : ℝ) / Real.logb q X ^ 2)
        =O[atTop] (fun X : powers q => (X : ℝ) ^ (1 - ε)) ↔
    (fun d : ℕ => A (Submonoid.pow q d) - S * (q : ℝ)^d / (d : ℝ)^2)
        =O[atTop] (fun d : ℕ => ((q : ℝ)^d) ^ (1 - ε)) := by
  rw [isBigO_powers_iff hq]
  simp only [Submonoid.pow_coe, Nat.cast_pow, logb_nat_pow hq]

end Submission.ChowlaAndTwinPrimeOverFqT
