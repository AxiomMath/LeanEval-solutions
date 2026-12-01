module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MobiusDivisorSum
public import LeanEval.Chowla.ChowlaDraft.PolynomialTotient

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Euler factors and totients of squarefree moduli

Multiplicativity of the polynomial totient over pairwise coprime factors, Euler's formula for squarefree monic moduli, the Möbius sign of a product of distinct primes, and the finite Euler product with Möbius/totient coefficients.
-/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- Totient of a finite product of pairwise coprime polynomials. -/
theorem polynomialTotient_prod (s : Finset F[X])
    (hs : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → IsCoprime P Q) :
    polynomialTotient (∏ P ∈ s, P) = ∏ P ∈ s, polynomialTotient P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P s hP ih =>
      rw [Finset.prod_insert hP, Finset.prod_insert hP, polynomialTotient_mul]
      · rw [ih (fun Q hQ R hR hQR ↦ hs Q (Finset.mem_insert_of_mem hQ)
          R (Finset.mem_insert_of_mem hR) hQR)]
      · apply IsCoprime.prod_right
        intro Q hQ
        exact hs P (Finset.mem_insert_self P s) Q (Finset.mem_insert_of_mem hQ)
          (fun heq ↦ hP (heq ▸ hQ))

/-- Distinct monic irreducibles give multiplicative totient factors. -/
theorem polynomialTotient_prod_monic_irreducible (s : Finset F[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) :
    polynomialTotient (∏ P ∈ s, P) = ∏ P ∈ s, polynomialTotient P := by
  apply polynomialTotient_prod
  intro P hP Q hQ hne
  rcases (hs P hP).1.isCoprime_or_dvd Q with h | h
  · exact h
  · exact (hne (Polynomial.eq_of_monic_of_associated (hs P hP).2 (hs Q hQ).2
      ((hs P hP).1.associated_of_dvd (hs Q hQ).1 h))).elim

/-- A squarefree monic polynomial is the product of its distinct normalized factors. -/
theorem prod_distinct_normalizedFactors_of_squarefree {M : F[X]} (hM : M.Monic)
    (hMs : Squarefree M) : (∏ P ∈ (normalizedFactors M).toFinset, P) = M := by
  have hn := (squarefree_iff_nodup_normalizedFactors hM.ne_zero).mp hMs
  change (normalizedFactors M).toFinset.prod id = M
  rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn,
    prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]

/-- Euler's totient formula for a squarefree monic modulus, including the unit modulus. -/
theorem polynomialTotient_squarefree_monic {M : F[X]} (hM : M.Monic)
    (hMs : Squarefree M) :
    polynomialTotient M =
      ∏ P ∈ (normalizedFactors M).toFinset, (Nat.card F ^ P.natDegree - 1) := by
  have hs (P) (hP : P ∈ (normalizedFactors M).toFinset) : Irreducible P ∧ P.Monic := by
    have h := (Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp
      (Multiset.mem_toFinset.mp hP)
    exact ⟨h.1, h.2.1⟩
  calc
    polynomialTotient M = polynomialTotient (∏ P ∈ (normalizedFactors M).toFinset, P) :=
      congrArg polynomialTotient (prod_distinct_normalizedFactors_of_squarefree hM hMs).symm
    _ = ∏ P ∈ (normalizedFactors M).toFinset, polynomialTotient P :=
      polynomialTotient_prod_monic_irreducible _ hs
    _ = _ := Finset.prod_congr rfl (fun P hP ↦ polynomialTotient_of_irreducible (hs P hP).1)

/-- The Möbius sign of a product of distinct monic irreducibles. -/
theorem moebius_prod_monic_irreducible (s : Finset F[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) :
    moebius (∏ P ∈ s, P) = (-1 : ℤ) ^ s.card := by
  apply moebius_primeSubsetProduct
    (Polynomial.monic_prod_of_monic s id (fun P hP ↦ (hs P hP).2))
  change s ⊆ (normalizedFactors (∏ P ∈ s, P)).toFinset
  rw [normalizedFactors_prod_monic_irreducible s hs, Finset.val_toFinset]

/-- The finite weighted Euler product has the expected Möbius/totient coefficients. -/
theorem prod_totient_euler_factors_weighted (s : Finset F[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) (x : ℝ) :
    (∏ P ∈ s, (1 - x ^ P.natDegree / (polynomialTotient P : ℝ))) =
      ∑ t ∈ s.powerset, (moebius (∏ P ∈ t, P) : ℝ) * x ^ (∏ P ∈ t, P).natDegree /
        (polynomialTotient (∏ P ∈ t, P) : ℝ) := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hprops (P) (hP : P ∈ t) := hs P (hts hP)
  rw [moebius_prod_monic_irreducible t hprops,
    polynomialTotient_prod_monic_irreducible t hprops,
    Polynomial.natDegree_prod_of_monic t (fun P ↦ P) (fun P hP ↦ (hprops P hP).2)]
  simp only [Finset.prod_neg, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum,
    Nat.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The finite Euler product at weight one. -/
theorem prod_totient_euler_factors (s : Finset F[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) :
    (∏ P ∈ s, (1 - 1 / (polynomialTotient P : ℝ))) =
      ∑ t ∈ s.powerset, (moebius (∏ P ∈ t, P) : ℝ) /
        (polynomialTotient (∏ P ∈ t, P) : ℝ) := by
  simpa only [one_pow, mul_one] using prod_totient_euler_factors_weighted s hs 1

end ChowlaAndTwinPrimeOverFqT
