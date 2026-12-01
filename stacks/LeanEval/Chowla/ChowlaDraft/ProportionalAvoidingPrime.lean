module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.SmallAvoidingPrime

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Monic irreducibles avoiding a given polynomial

Existence of monic irreducible polynomials of prescribed (prime) degree not dividing a given nonzero `Q`, with a uniform proportional version used to choose auxiliary primes in the sieve.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid Filter
open scoped Polynomial

variable {F : Type*} [Field F]

/-- A squarefree polynomial of larger degree has a monic irreducible factor
missing from a given nonzero polynomial. -/
theorem exists_squarefree_factor_not_dvd {f Q : F[X]} (hf : f ≠ 0)
    (hsf : Squarefree f) (hQ : Q ≠ 0) (hdeg : Q.natDegree < f.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ Q ∧ P ∣ f := by
  classical
  by_contra hnone
  have hdiv : f ∣ Q := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors hf hQ).mpr
    apply (Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hf).mp hsf)).mpr
    intro P hP
    obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hP
    apply (Polynomial.mem_normalizedFactors_iff hQ).mpr
    refine ⟨hi, hm, ?_⟩
    by_contra havoid
    exact hnone ⟨P, hm, hi, havoid, hd⟩
  exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hQ)) hdeg

variable [Finite F]

/-- Avoiding all linear factors forces a Frobenius factor to have the prescribed
prime degree. -/
theorem exists_prime_degree_monic_irreducible_not_dvd {Q : F[X]} (hQ : Q ≠ 0)
    {r : ℕ} (hr : r.Prime) (hdeg : Q.natDegree + Nat.card F < Nat.card F ^ r) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ Q ∧ P.natDegree = r := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hq : 1 < Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F)
  let f : F[X] := X ^ (Nat.card F) ^ r - X
  let g : F[X] := X ^ (Nat.card F) ^ 1 - X
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F hr.ne_zero hq
  have hg : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F (by norm_num) hq
  have hfd : f.natDegree = Nat.card F ^ r :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hr.ne_zero hq
  have hgd : g.natDegree = Nat.card F := by
    simpa only [g, pow_one] using
      FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by norm_num : (1 : ℕ) ≠ 0) hq
  have hsf : Squarefree f := by
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    have hc : ringChar F ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card, hn]
      exact dvd_pow_self _ (Nat.ne_of_gt n.pos)
    exact (galois_poly_separable (ringChar F) _
      (hc.trans (dvd_pow_self _ hr.ne_zero))).squarefree
  have hprod : (Q * g).natDegree < f.natDegree := by
    rw [natDegree_mul hQ hg, hgd, hfd]
    exact hdeg
  obtain ⟨P, hm, hi, havoid, hd⟩ :=
    exists_squarefree_factor_not_dvd hf hsf (mul_ne_zero hQ hg) hprod
  refine ⟨P, hm, hi, fun h => havoid (dvd_mul_of_dvd_left h g), ?_⟩
  have hPd := hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hd
  rcases (Nat.dvd_prime hr).mp hPd with hlin | heq
  · have hPg : P ∣ g := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by simp [hlin])
    exact False.elim (havoid (dvd_mul_of_dvd_right hPg Q))
  · exact heq

/-- A linearly bounded nonzero polynomial can be avoided by a monic irreducible
whose degree lies in a prescribed proportional interval. The threshold is
uniform in the polynomial, and the integer degree can itself be chosen prime. -/
theorem exists_uniform_proportional_monic_irreducible_not_dvd {K θ : ℝ}
    (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Q : F[X], Q ≠ 0 →
      (Q.natDegree : ℝ) ≤ K * (d : ℝ) →
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P ∣ Q ∧
        θ * (d : ℝ) / 2 < (P.natDegree : ℝ) ∧
        (P.natDegree : ℝ) ≤ θ * (d : ℝ) ∧ P.natDegree.Prime := by
  have hq : (1 : ℝ) < Nat.card F := by
    let := Fintype.ofFinite F
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hq0 : (0 : ℝ) < Nat.card F := zero_lt_one.trans hq
  have hb := eventually_linear_lt_pow_nat_floor hq
    (show 0 ≤ K + (Nat.card F : ℝ) by positivity) (show 0 < θ / 2 by positivity)
  have hev : ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
      0 < ⌊θ / 2 * (d : ℝ)⌋₊ ∧
      (K + (Nat.card F : ℝ)) * (d : ℝ) <
        (Nat.card F : ℝ) ^ ⌊θ / 2 * (d : ℝ)⌋₊ := by
    filter_upwards [hb, eventually_ge_atTop 1] with d hd h1
    exact ⟨h1, hd⟩
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp hev
  refine ⟨d₀, fun d hd Q hQ hdeg => ?_⟩
  obtain ⟨h1, hm, hb⟩ := hd₀ d hd
  obtain ⟨r, hr, hrl, hru⟩ := Nat.exists_prime_lt_and_le_two_mul
    ⌊θ / 2 * (d : ℝ)⌋₊ (Nat.ne_of_gt hm)
  have hdeg' : Q.natDegree + Nat.card F < Nat.card F ^ r := by
    have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
    have ha : (Q.natDegree : ℝ) + Nat.card F ≤
        (K + (Nat.card F : ℝ)) * (d : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1' hq0.le]
    have hc := (ha.trans_lt hb).trans_le
      (pow_le_pow_right₀ hq.le (Nat.le_of_lt hrl))
    exact_mod_cast hc
  obtain ⟨P, hP, hi, havoid, hPd⟩ :=
    exists_prime_degree_monic_irreducible_not_dvd hQ hr hdeg'
  refine ⟨P, hP, hi, havoid, ?_, ?_, by simpa only [hPd] using hr⟩
  · rw [hPd]
    have hh : (⌊θ / 2 * (d : ℝ)⌋₊ : ℝ) + 1 ≤ r := by exact_mod_cast hrl
    have hf := Nat.lt_floor_add_one (θ / 2 * (d : ℝ))
    linarith
  · rw [hPd]
    have hh : (r : ℝ) ≤ 2 * (⌊θ / 2 * (d : ℝ)⌋₊ : ℝ) := by exact_mod_cast hru
    have hf := Nat.floor_le (show 0 ≤ θ / 2 * (d : ℝ) by positivity)
    linarith

end ChowlaAndTwinPrimeOverFqT
