module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ExponentialSaving

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Small primes avoiding a polynomial

A nonzero polynomial of degree below `q^r` is not divisible by some monic irreducible of degree at most `r`; a uniform version holds for all polynomials of linearly bounded degree, with a prime of degree at most any prescribed power of the degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- A nonzero polynomial of degree below `q^r` omits a prime of degree at most `r`. -/
theorem exists_small_monic_irreducible_not_dvd {Q : F[X]} (hQ : Q ≠ 0)
    {r : ℕ} (hr : 0 < r) (hdeg : Q.natDegree < Nat.card F ^ r) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ Q ∧ P.natDegree ≤ r := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hq : 1 < Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F)
  let f : F[X] := X ^ (Nat.card F) ^ r - X
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F (by omega) hq
  have hfd : f.natDegree = Nat.card F ^ r :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by omega) hq
  have hsf : Squarefree f := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
    have hc : ringChar F ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card, hn]
      exact dvd_pow_self _ (Nat.ne_of_gt n.pos)
    exact (galois_poly_separable (ringChar F) _
      (hc.trans (dvd_pow_self _ (by omega)))).squarefree
  by_contra hnone
  have hdiv : f ∣ Q := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors hf hQ).mpr
    apply (Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hf).mp hsf)).mpr
    intro P hP
    obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hP
    apply (Polynomial.mem_normalizedFactors_iff hQ).mpr
    refine ⟨hi, hm, ?_⟩
    by_contra havoid
    apply hnone
    exact ⟨P, hm, hi, havoid, Nat.le_of_dvd hr
      (hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hd)⟩
  have := Polynomial.natDegree_le_of_dvd hdiv hQ
  omega

/-- Exponential growth dominates a linear bound even after taking a linear floor
of the exponent. The threshold depends only on the numerical parameters. -/
theorem eventually_linear_lt_pow_nat_floor {q K θ : ℝ} (hq : 1 < q)
    (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∀ᶠ d : ℕ in atTop, 0 < ⌊θ * (d : ℝ)⌋₊ ∧
      K * (d : ℝ) < q ^ ⌊θ * (d : ℝ)⌋₊ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsmall : (fun d : ℕ => (K + 1) * (d : ℝ)) =o[atTop]
      (fun d : ℕ => q ^ (θ * (d : ℝ))) := by
    have h := (isLittleO_nat_pow_mul_rpow hq hθ 1).const_mul_left (K + 1)
    simpa only [pow_one, zero_mul, Real.rpow_zero, mul_one] using h
  have hb := hsmall.bound (inv_pos.mpr hq0)
  have hpos : ∀ᶠ d : ℕ in atTop, 0 < ⌊θ * (d : ℝ)⌋₊ :=
    (tendsto_nat_floor_mul_atTop θ hθ).eventually (eventually_gt_atTop 0)
  filter_upwards [hb, hpos] with d hd hp
  refine ⟨hp, ?_⟩
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg d)),
    Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)] at hd
  have hexp : q ^ (θ * (d : ℝ)) < q ^ ⌊θ * (d : ℝ)⌋₊ * q := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hq (Nat.lt_floor_add_one (θ * (d : ℝ)))
    simpa only [Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one] using h
  calc
    K * (d : ℝ) ≤ (K + 1) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    _ ≤ q⁻¹ * q ^ (θ * (d : ℝ)) := hd
    _ < q⁻¹ * (q ^ ⌊θ * (d : ℝ)⌋₊ * q) :=
      mul_lt_mul_of_pos_left hexp (inv_pos.mpr hq0)
    _ = q ^ ⌊θ * (d : ℝ)⌋₊ := by field_simp

/-- Uniformly over all nonzero polynomials of linearly bounded degree, a prime
avoiding that polynomial has degree at most any prescribed positive linear rate.
The threshold is chosen before the polynomial. -/
theorem exists_uniform_small_monic_irreducible_not_dvd {K θ : ℝ}
    (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Q : F[X], Q ≠ 0 →
      (Q.natDegree : ℝ) ≤ K * (d : ℝ) →
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ Q ∧
        (P.natDegree : ℝ) ≤ θ * (d : ℝ) := by
  have hq : (1 : ℝ) < Nat.card F := by
    let := Fintype.ofFinite F
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp
    (eventually_linear_lt_pow_nat_floor hq hK hθ)
  refine ⟨d₀, fun d hd Q hQ hdeg => ?_⟩
  obtain ⟨hr, hb⟩ := hd₀ d hd
  have hdeg' : Q.natDegree < Nat.card F ^ ⌊θ * (d : ℝ)⌋₊ := by
    exact_mod_cast hdeg.trans_lt hb
  obtain ⟨P, hm, hi, havoid, hPd⟩ := exists_small_monic_irreducible_not_dvd hQ hr hdeg'
  refine ⟨P, hm, hi, havoid, ?_⟩
  exact (Nat.cast_le.mpr hPd).trans (Nat.floor_le (mul_nonneg hθ.le (Nat.cast_nonneg d)))

end ChowlaAndTwinPrimeOverFqT
