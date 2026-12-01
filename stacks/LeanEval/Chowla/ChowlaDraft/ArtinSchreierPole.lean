module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Poles of Artin–Schreier right-hand sides and the Kloosterman function

A positive pole of order prime to `p` obstructs being a `p`-power difference. Defines the Kloosterman rational function `kloostermanRatFunc a b`, shows it is not an Artin–Schreier coboundary, and treats its constant twists.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped WithZero
open WithZero
open scoped Classical

/-- A positive pole whose order is not divisible by `p` cannot be a `p`-power difference.
The valuation argument itself does not need a characteristic hypothesis. -/
theorem ne_pow_sub_of_valuation_pole {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {p : ℕ} (hp : 1 < p) {f : K} {d : ℤ}
    (hf : v f = exp d) (hd : 0 < d) (hpd : ¬(p : ℤ) ∣ d) (z : K) :
    f ≠ z^p-z := by
  intro heq
  have hfone : 1 < v f := by rw [hf, ←exp_zero]; exact exp_lt_exp.mpr hd
  by_cases hz : v z ≤ 1
  · have hpow : v (z^p) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hz
    have hsub := v.map_sub_le hpow hz
    rw [←heq] at hsub
    exact (not_le_of_gt hfone) hsub
  · have hz1 : 1 < v z := lt_of_not_ge hz
    have hz0 : v z ≠ 0 := ne_of_gt (zero_lt_one.trans hz1)
    have hvz : v z = exp (log (v z)) := (exp_log hz0).symm
    have hlog : 0 < log (v z) := by
      apply exp_lt_exp.mp
      simpa only [exp_zero, ←hvz] using hz1
    have hpow : v z < v (z^p) := by
      rw [map_pow, hvz, ←exp_nsmul]
      apply exp_lt_exp.mpr
      simp only [nsmul_eq_mul]
      have hpZ : (1 : ℤ) < p := by exact_mod_cast hp
      nlinarith
    have hsub := v.map_sub_eq_of_lt_left hpow
    rw [←heq, hf, map_pow, hvz, ←exp_nsmul] at hsub
    have horder := exp_injective hsub
    apply hpd
    refine ⟨log (v z), ?_⟩
    simpa only [nsmul_eq_mul] using horder

/-- The rational function defining the Kloosterman Artin–Schreier cover. -/
noncomputable def kloostermanRatFunc {k : Type*} [Field k] (a b : k) : RatFunc k :=
  RatFunc.C a * RatFunc.X + RatFunc.C b / RatFunc.X

/-- Its pole at infinity has exact order one whenever `a` is nonzero, including `b = 0`. -/
theorem kloostermanRatFunc_inftyValuation {k : Type*} [Field k] {a : k}
    (ha : a ≠ 0) (b : k) :
    RatFunc.inftyValuation k (kloostermanRatFunc a b) = exp 1 := by
  classical
  let v := RatFunc.inftyValuation k
  have hleft : v (RatFunc.C a * RatFunc.X) = exp 1 := by
    rw [map_mul, RatFunc.inftyValuation.C k ha, RatFunc.inftyValuation.X, one_mul]
  have hright : v (RatFunc.C b / RatFunc.X) < exp 1 := by
    by_cases hb : b = 0
    · simp [hb, v]
    · rw [map_div₀, RatFunc.inftyValuation.C k hb, RatFunc.inftyValuation.X,
        one_div, ←exp_neg]
      exact exp_lt_exp.mpr (by omega)
  change v (RatFunc.C a * RatFunc.X + RatFunc.C b / RatFunc.X) = exp 1
  rw [v.map_add_eq_of_lt_left (hright.trans_eq hleft.symm), hleft]

/-- The Kloosterman rational function is never an Artin–Schreier coboundary. -/
theorem kloostermanRatFunc_ne_pow_sub {k : Type*} [Field k] {p : ℕ}
    (hp : p.Prime) {a : k} (ha : a ≠ 0) (b : k) (z : RatFunc k) :
    kloostermanRatFunc a b ≠ z^p-z := by
  classical
  apply ne_pow_sub_of_valuation_pole (RatFunc.inftyValuation k) hp.one_lt
    (kloostermanRatFunc_inftyValuation ha b) (by omega) ?_ z
  intro h
  have hp1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  rcases hp1 with h | h <;> have := hp.one_lt <;> omega

/-- An additive constant twist of the Kloosterman rational function. -/
noncomputable def kloostermanTwistRatFunc {k : Type*} [Field k] (a b c : k) : RatFunc k :=
  kloostermanRatFunc a b + RatFunc.C c

@[simp] theorem kloostermanTwistRatFunc_zero {k : Type*} [Field k] (a b : k) :
    kloostermanTwistRatFunc a b 0 = kloostermanRatFunc a b := by
  simp [kloostermanTwistRatFunc]

/-- Additive constant twists retain the exact infinity pole of order one. -/
theorem kloostermanTwistRatFunc_inftyValuation {k : Type*} [Field k] {a : k}
    (ha : a ≠ 0) (b c : k) :
    RatFunc.inftyValuation k (kloostermanTwistRatFunc a b c) = exp 1 := by
  classical
  let v := RatFunc.inftyValuation k
  have hc : v (RatFunc.C c) ≤ 1 := by
    by_cases hc : c = 0
    · simp [hc, v]
    · rw [RatFunc.inftyValuation.C k hc]
  have hleft : v (kloostermanRatFunc a b) = exp 1 := kloostermanRatFunc_inftyValuation ha b
  have hlt : v (RatFunc.C c) < v (kloostermanRatFunc a b) := by
    rw [hleft]
    exact hc.trans_lt (by simpa only [←exp_zero] using
      (exp_lt_exp.mpr (show (0 : ℤ) < 1 by omega)))
  exact (v.map_add_eq_of_lt_left hlt).trans hleft

/-- Every additive constant twist also fails to be an Artin–Schreier coboundary. -/
theorem kloostermanTwistRatFunc_ne_pow_sub {k : Type*} [Field k] {p : ℕ}
    (hp : p.Prime) {a : k} (ha : a ≠ 0) (b c : k) (z : RatFunc k) :
    kloostermanTwistRatFunc a b c ≠ z^p-z := by
  classical
  apply ne_pow_sub_of_valuation_pole (RatFunc.inftyValuation k) hp.one_lt
    (kloostermanTwistRatFunc_inftyValuation ha b c) (by omega) ?_ z
  intro h
  have hp1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  rcases hp1 with h | h <;> have := hp.one_lt <;> omega

end ChowlaAndTwinPrimeOverFqT
