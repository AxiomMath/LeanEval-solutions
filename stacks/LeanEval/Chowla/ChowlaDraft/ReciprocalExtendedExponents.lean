module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Exponent bookkeeping for the extended reciprocal range

Real-variable inequalities among the exponents `m, d, c, s, t` showing the Type I and Type II reciprocal bounds combine in the extended range (`reciprocal_extended_full_residue`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

/-- The Vaughan cutoff is positive and less than half the target degree
throughout the nontrivial extended reciprocal range. -/
theorem reciprocal_extended_cutoff {m d : ℝ} (hlo : 6*m/7< d)
    (hhi : 13*d≤14*m) : 0< m/4-d/8 ∧ 2*(m/4-d/8)< d := by
  constructor <;> linarith

/-- Both Type I exponents fit the target reciprocal exponent. -/
theorem reciprocal_extended_typeI {m d c : ℝ} (hlo : 6*m/7< d)
    (hhi : 13*d≤14*m) (hcm : c≤ m) (hdc : d/4< c) :
    d-c≤3*m/16+25*d/32 ∧ 2*(m/4-d/8)+c/2≤3*m/16+25*d/32 := by
  constructor <;> linarith

/-- First short-energy term, before imposing the `s≤ c` prefactor branch. -/
theorem reciprocal_extended_short_first {m d c s t : ℝ}
    (hcm : c≤ m) (hst : s+t=d) (htu : m/4-d/8< t) :
    (3*s+c)/4+2*t/4≤3*m/16+25*d/32 := by
  linarith

/-- Second short-energy term; its range only requires `d≤2m`. -/
theorem reciprocal_extended_short_second {m d c s t : ℝ}
    (hcm : c≤ m) (hdm : d≤2*m) (hst : s+t=d) (hts : t≤ s) :
    (3*s+c)/4+(7*t/2-c/2)/4≤3*m/16+25*d/32 := by
  linarith

/-- First energy term after the prefactor becomes `s`. -/
theorem reciprocal_extended_long_first {m d s t : ℝ} (hm : 0≤ m)
    (hhi : 13*d≤14*m) (hst : s+t=d) (htu : m/4-d/8< t) :
    s+t/2≤3*m/16+25*d/32 := by
  linarith

/-- The limiting Type II branch is valid up to exactly `13d≤14m`. -/
theorem reciprocal_extended_long_second {m d c s t : ℝ}
    (hhi : 13*d≤14*m) (hdc : d/4< c) (hst : s+t=d) (htu : m/4-d/8< t) :
    s+7*t/8-c/8≤3*m/16+25*d/32 := by
  linarith

/-- When the shorter factor exceeds the conductor, residue counting fits the same target. -/
theorem reciprocal_extended_full_residue {m d c : ℝ} (hm : 0≤ m)
    (hhi : 13*d≤14*m) (hdc : d/4< c) :
    d-c/4≤3*m/16+25*d/32 := by
  linarith

/-- The two short-energy exponents and the full-residue exponent in one exact expression. -/
noncomputable def reciprocalEnergyExponent (c t : ℝ) : ℝ :=
  if t≤ c then max (2*t) (7*t/2-c/2) else 4*t-c

/-- The actual max-prefactor and piecewise energy formula satisfy the audited exponent bound. -/
theorem reciprocal_extended_typeII {m d c s t : ℝ} (hm : 0≤ m)
    (hhi : 13*d≤14*m) (hcm : c≤ m) (hdc : d/4< c)
    (hst : s+t=d) (hts : t≤ s) (htu : m/4-d/8< t) :
    (3*s+max c s)/4+reciprocalEnergyExponent c t/4≤3*m/16+25*d/32 := by
  by_cases htc : t≤ c
  · unfold reciprocalEnergyExponent
    rw [ite_eq_left htc]
    by_cases hsc : s≤ c
    · rw [max_eq_left hsc]
      have h₁ := reciprocal_extended_short_first hcm hst htu
      have h₂ := reciprocal_extended_short_second hcm (by linarith : d≤2*m) hst hts
      rcases le_total (2*t) (7*t/2-c/2) with hh | hh
      · rw [max_eq_right hh]
        exact h₂
      · rw [max_eq_left hh]
        exact h₁
    · rw [max_eq_right (le_of_not_ge hsc)]
      have h₁ := reciprocal_extended_long_first hm hhi hst htu
      have h₂ := reciprocal_extended_long_second hhi hdc hst htu
      rcases le_total (2*t) (7*t/2-c/2) with hh | hh
      · rw [max_eq_right hh]
        linarith only [h₂]
      · rw [max_eq_left hh]
        linarith only [h₁]
  · unfold reciprocalEnergyExponent
    rw [ite_eq_right htc,max_eq_right (by linarith : c≤ s)]
    have hh := reciprocal_extended_full_residue hm hhi hdc
    linarith only [hh,hst]

/-- The earlier degree range needs only the trivial estimate. -/
theorem reciprocal_extended_trivial_range {m d : ℝ} (h : 7*d≤6*m) :
    d≤3*m/16+25*d/32 := by
  linarith

/-- There is a positive linear margin beyond the benchmark-only small-conductor exponent. -/
theorem reciprocal_extended_small_conductor_margin {m d : ℝ} (hhi : 13*d≤14*m) :
    13*d/14+3*d/112≤3*m/16+25*d/32 := by
  linarith

/-- A base at least 128 absorbs the elementary binomial loss with the stated exact exponent. -/
theorem reciprocal_binomial_loss_rpow {q d : ℝ} (hq : 128≤ q) (hd : 0≤ d) :
    (2 : ℝ)^(5*d/4)≤ q^(5*d/28) := by
  calc
    (2 : ℝ)^(5*d/4) = ((2 : ℝ)^(7 : ℝ))^(5*d/28) := by
      rw [←Real.rpow_mul (by norm_num : 0≤(2 : ℝ))]
      congr 1
      ring
    _ ≤ q^(5*d/28) := Real.rpow_le_rpow (by positivity) (by norm_num; exact hq)
      (by positivity)

/-- The small-conductor binomial loss fits below the common target exponent. -/
theorem reciprocal_small_conductor_rpow {q m d : ℝ} (hq : 128≤ q)
    (hd : 0≤ d) (hhi : 13*d≤14*m) :
    q^(3*d/4)*(2 : ℝ)^(5*d/4)≤ q^(3*m/16+25*d/32) := by
  have hq1 : 1≤ q := by linarith
  have hq0 : 0< q := by linarith
  calc
    q^(3*d/4)*(2 : ℝ)^(5*d/4) ≤ q^(3*d/4)*q^(5*d/28) :=
      mul_le_mul_of_nonneg_left (reciprocal_binomial_loss_rpow hq hd)
        (Real.rpow_nonneg hq0.le _)
    _ = q^(13*d/14) := by rw [←Real.rpow_add hq0]; congr 1; ring
    _ ≤ q^(3*m/16+25*d/32) := Real.rpow_le_rpow_of_exponent_le hq1
      (by have hh := reciprocal_extended_small_conductor_margin hhi; linarith)

/-- An integral degree above the natural floor is strictly above the real cutoff. -/
theorem reciprocal_floor_lt_iff {u : ℝ} (hu : 0≤ u) (t : ℕ) :
    ⌊u⌋₊< t ↔ u<(t : ℝ) := Nat.floor_lt hu

/-- The rounded Vaughan cutoff satisfies both the decomposition and Type II requirements. -/
theorem reciprocal_extended_floor_cutoff {m d : ℕ}
    (hlo : 6*(m : ℝ)/7< d) (hhi : 13*(d : ℝ)≤14*m) :
    2*⌊(m : ℝ)/4-(d : ℝ)/8⌋₊< d ∧
      ∀ t : ℕ, ⌊(m : ℝ)/4-(d : ℝ)/8⌋₊< t → (m : ℝ)/4-(d : ℝ)/8< t := by
  obtain ⟨hu,hud⟩ := reciprocal_extended_cutoff hlo hhi
  refine ⟨?_,fun t ht => (reciprocal_floor_lt_iff hu.le t).mp ht⟩
  have hf := Nat.floor_le hu.le
  have hh : 2*(⌊(m : ℝ)/4-(d : ℝ)/8⌋₊ : ℝ)<(d : ℝ) := by linarith
  exact_mod_cast hh

/-- The extended degree range controls every loss measured in `m+d`. -/
theorem reciprocal_extended_total_degree {m d : ℝ} (hhi : 13*d≤14*m) :
    m+d≤27*m/13 := by
  linarith

/-- Choose the auxiliary loss before the modulus: `η=13θ/27` suffices uniformly. -/
theorem reciprocal_extended_loss_slack {m d θ : ℝ} (hθ : 0≤θ)
    (hhi : 13*d≤14*m) : (13*θ/27)*(m+d)≤θ*m := by
  have hh := mul_le_mul_of_nonneg_left (reciprocal_extended_total_degree hhi)
    (show 0≤13*θ/27 by positivity)
  nlinarith only [hh]

/-- A uniform multiplicative loss is absorbed by the target's `θm` slack. -/
theorem reciprocal_extended_rpow_loss {q m d θ E : ℝ} (hq : 1≤ q) (hθ : 0≤θ)
    (hhi : 13*d≤14*m) (hE : E≤3*m/16+25*d/32) :
    q^((13*θ/27)*(m+d))*q^E≤ q^((3/16+θ)*m+25*d/32) := by
  have hq0 : 0< q := lt_of_lt_of_le zero_lt_one hq
  rw [←Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hh := reciprocal_extended_loss_slack hθ hhi
  nlinarith only [hh,hE]

end ChowlaAndTwinPrimeOverFqT
