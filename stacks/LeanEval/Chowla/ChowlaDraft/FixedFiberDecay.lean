module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ExponentialSaving

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Decay from fixed-fiber envelopes

Elementary real-analysis lemmas showing that sequences bounded by a good/bad derivative-fiber envelope with a strictly smaller exponential rate are little-o of the main term, including ceiling-of-`d/p` estimates.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics

/-- The integral derivative-fiber exponent differs from `d/p` by at most one. -/
theorem ceil_div_cast_bounds {p : ℕ} (hp : 0< p) (d : ℕ) :
    (d : ℝ)/(p : ℝ) ≤ (((d+p-1)/p : ℕ) : ℝ) ∧
      (((d+p-1)/p : ℕ) : ℝ) ≤ (d : ℝ)/(p : ℝ)+1 := by
  have hpR : (0 : ℝ)< p := by exact_mod_cast hp
  have hlo : d ≤ (d+p-1)/p*p := by
    have h := Nat.lt_div_mul_add (a := d+p-1) hp
    omega
  have hhi : (d+p-1)/p*p ≤ d+p :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  constructor
  · apply (div_le_iff₀ hpR).mpr
    exact_mod_cast hlo
  · have h : (((d+p-1)/p : ℕ) : ℝ) ≤ ((d : ℝ)+p)/p := by
      apply (le_div_iff₀ hpR).mpr
      exact_mod_cast hhi
    simpa only [add_div, div_self hpR.ne'] using h

/-- A fixed-data good/bad fiber envelope has a strictly smaller exponential rate. -/
theorem fixed_fiber_envelope_le {q α β Cbad Cgood : ℝ} {p : ℕ}
    (hq : 1< q) (hp : 0< p) (hβ : 0≤β) (hbad : 0≤ Cbad) (hgood : 0≤ Cgood)
    (d : ℕ) :
    Cbad*q^(α*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
      Cgood*q^((d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ)) ≤
    (Cbad*q)*q^((α+1/(p : ℝ))*(d : ℝ)) +
      Cgood*q^((1-β/(p : ℝ))*(d : ℝ)) := by
  have ht := ceil_div_cast_bounds hp d
  have hq0 : 0< q := lt_trans zero_lt_one hq
  apply add_le_add
  · calc
      Cbad*q^(α*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) ≤
          Cbad*q^(((α+1/(p : ℝ))*(d : ℝ))+1) := by
        apply mul_le_mul_of_nonneg_left _ hbad
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        simp only [div_eq_mul_inv] at ht ⊢
        nlinarith [ht.2]
      _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring
  · apply mul_le_mul_of_nonneg_left _ hgood
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have h := mul_le_mul_of_nonneg_left ht.1 hβ
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith

/-- Any sequence bounded eventually by the good/bad fiber envelope is little-o of
`q^d`; the good and bad estimates remain explicit hypotheses. -/
theorem isLittleO_of_fixed_fiber_envelope {A : Type*} [Norm A] (a : ℕ → A)
    {q α β Cbad Cgood : ℝ} {p : ℕ} (hq : 1< q) (hp : 0< p)
    (hα : α+1/(p : ℝ)<1) (hβ : 0<β) (hbad : 0≤ Cbad) (hgood : 0≤ Cgood)
    (ha : ∀ᶠ d : ℕ in atTop,
      ‖a d‖ ≤ Cbad*q^(α*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
        Cgood*q^((d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ))) :
    a =o[atTop] (fun d : ℕ => q^d) := by
  have hpR : (0 : ℝ)< p := by exact_mod_cast hp
  have hβrate : 1-β/(p : ℝ)<1 := sub_lt_self _ (div_pos hβ hpR)
  have hb : (fun d : ℕ => (Cbad*q)*q^((α+1/(p : ℝ))*(d : ℝ))) =o[atTop]
      (fun d : ℕ => q^d) := by
    simpa only [pow_zero, one_mul, Real.rpow_natCast] using
      (isLittleO_nat_pow_mul_rpow hq hα 0).const_mul_left (Cbad*q)
  have hg : (fun d : ℕ => Cgood*q^((1-β/(p : ℝ))*(d : ℝ))) =o[atTop]
      (fun d : ℕ => q^d) := by
    simpa only [pow_zero, one_mul, Real.rpow_natCast] using
      (isLittleO_nat_pow_mul_rpow hq hβrate 0).const_mul_left Cgood
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [ha, (hb.add hg).bound hc] with d hd hdecay
  apply (hd.trans (fixed_fiber_envelope_le hq hp hβ.le hbad hgood d)).trans
  exact (le_abs_self _).trans hdecay

/-- A strict interval-to-modulus slope gap eventually absorbs every fixed additive
cost in the modulus degree. -/
theorem eventually_mul_affine_le_ceil_div {p k : ℕ} (hp : 0< p) {η : ℝ}
    (hη : η*(k : ℝ)<1/(p : ℝ)) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      η*((k : ℝ)*(d : ℝ)+C) ≤ (((d+p-1)/p : ℕ) : ℝ) := by
  have hgap : 0<1/(p : ℝ)-η*(k : ℝ) := sub_pos.mpr hη
  have hd : ∀ᶠ d : ℕ in atTop,
      η*C/(1/(p : ℝ)-η*(k : ℝ)) ≤ (d : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hd] with d hd
  have h := (div_le_iff₀ hgap).mp hd
  have ht := (ceil_div_cast_bounds hp d).1
  apply le_trans _ ht
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith

/-- Every fixed degree eventually fits in the derivative-fiber interval. -/
theorem eventually_le_ceil_div {p : ℕ} (hp : 0< p) (N : ℕ) :
    ∀ᶠ d : ℕ in atTop, N ≤ (d+p-1)/p := by
  have hpR : (0 : ℝ)< p := by exact_mod_cast hp
  have h := eventually_mul_affine_le_ceil_div (k := 0) (η := 1) hp
    (by simpa only [Nat.cast_zero, mul_zero] using (one_div_pos.mpr hpR)) (N : ℝ)
  filter_upwards [h] with d hd
  exact_mod_cast (by simpa only [Nat.cast_zero, zero_mul, zero_add, one_mul] using hd :
    (N : ℝ) ≤ (((d+p-1)/p : ℕ) : ℝ))

end ChowlaAndTwinPrimeOverFqT
