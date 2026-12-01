module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Artin–Schreier polynomials: separability and irreducibility

Defines `artinSchreierPolynomial p f = X^p - X - f` over a field and proves it is nonzero, separable in characteristic `p`, and irreducible when it has no root and `p` is prime; also separability of the adjoined-root extension.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial

/-- Frobenius commutes with the field trace, including inseparable extensions. -/
theorem trace_pow_prime {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (p : ℕ) [Fact p.Prime] [CharP K p] (x : L) :
    Algebra.trace K L (x^p) = (Algebra.trace K L x)^p := by
  classical
  by_cases hs : Algebra.IsSeparable K L
  · let := hs
    let E := AlgebraicClosure K
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    apply (algebraMap K E).injective
    rw [map_pow (algebraMap K E), trace_eq_sum_embeddings E, trace_eq_sum_embeddings E,
      sum_pow_char]
    exact Finset.sum_congr rfl (fun σ _ => map_pow σ x p)
  · rw [Algebra.trace_eq_zero_of_not_isSeparable hs]
    simp [(Fact.out : p.Prime).ne_zero]

/-- The Artin–Schreier polynomial with right-hand side `f`. -/
noncomputable def artinSchreierPolynomial {K : Type*} [Field K] (p : ℕ) (f : K) : K[X] :=
  X^p-X-C f

/-- The Artin–Schreier polynomial has degree `p`. -/
@[simp] theorem artinSchreierPolynomial_natDegree {K : Type*} [Field K]
    {p : ℕ} (hp : 1 < p) (f : K) : (artinSchreierPolynomial p f).natDegree = p := by
  unfold artinSchreierPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa using hp
  · rw [natDegree_C, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp)]
    simpa using (lt_trans Nat.zero_lt_one hp)

/-- The Artin–Schreier polynomial is nonzero. -/
theorem artinSchreierPolynomial_ne_zero {K : Type*} [Field K]
    {p : ℕ} (hp : 1 < p) (f : K) : artinSchreierPolynomial p f ≠ 0 := by
  intro h
  have := artinSchreierPolynomial_natDegree hp f
  rw [h, natDegree_zero] at this
  omega

/-- In prime characteristic every Artin–Schreier polynomial is separable. -/
theorem artinSchreierPolynomial_separable {K : Type*} [Field K] (p : ℕ)
    [CharP K p] (f : K) : (artinSchreierPolynomial p f).Separable := by
  simpa [artinSchreierPolynomial, sub_eq_add_neg] using
    separable_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : K) (-1) (-f)
      dvd_rfl (isUnit_one.neg)

/-- An Artin–Schreier polynomial of prime degree is irreducible if it has no root.
A proper irreducible factor would yield a base-field root by dividing its root's trace
by the factor's degree. -/
theorem artinSchreierPolynomial_irreducible_of_no_root {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (f : K) (hf : ∀ z : K, f ≠ z^p-z) :
    Irreducible (artinSchreierPolynomial p f) := by
  classical
  have hp : p.Prime := Fact.out
  have hP := artinSchreierPolynomial_ne_zero hp.one_lt f
  have hnunit : ¬IsUnit (artinSchreierPolynomial p f) := by
    intro h
    have hdeg := natDegree_eq_zero_of_isUnit h
    rw [artinSchreierPolynomial_natDegree hp.one_lt] at hdeg
    exact hp.ne_zero hdeg
  obtain ⟨g, hg, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnunit hP
  suffices heq : g.natDegree = p from
    (associated_of_dvd_of_natDegree_le hgdvd hP
      (by rw [artinSchreierPolynomial_natDegree hp.one_lt, heq])).irreducible hg
  by_contra hne
  have hmpos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_irreducible hg)
  have hmlt : g.natDegree < p := lt_of_le_of_ne
    ((natDegree_le_of_dvd hgdvd hP).trans_eq (artinSchreierPolynomial_natDegree hp.one_lt f)) hne
  have hm0 : (g.natDegree : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K p g.natDegree).not.mpr (Nat.not_dvd_of_pos_of_lt hmpos hmlt)
  let : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  have : FiniteDimensional K L := Module.Finite.of_basis (AdjoinRoot.powerBasis hg.ne_zero).basis
  let α : L := AdjoinRoot.root g
  have hα : α^p-α = algebraMap K L f := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hgdvd (AdjoinRoot.eval₂_root g)
    simpa only [artinSchreierPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      sub_eq_zero, ←AdjoinRoot.algebraMap_eq] using h
  let t := Algebra.trace K L α
  have ht : t^p-t = (g.natDegree : K)*f := by
    rw [←trace_pow_prime, ←map_sub, hα, Algebra.trace_algebraMap,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim, nsmul_eq_mul]
  have hmF : (g.natDegree : K)^p = g.natDegree := by
    exact map_natCast (frobenius K p) g.natDegree
  apply hf (t/(g.natDegree : K))
  rw [div_pow, hmF, div_sub_div_same, ht, mul_div_cancel_left₀ f hm0]

/-- Adjoining a root of an irreducible separable polynomial gives a separable field extension. -/
theorem adjoinRoot_isSeparable_of_separable {K : Type*} [Field K] (g : K[X])
    [Fact (Irreducible g)] (hg : g.Separable) : Algebra.IsSeparable K (AdjoinRoot g) := by
  apply (separableClosure.eq_top_iff K (AdjoinRoot g)).mp
  apply top_unique
  rw [←IntermediateField.toSubalgebra_le_toSubalgebra]
  change (⊤ : Subalgebra K (AdjoinRoot g)) ≤ _
  rw [←AdjoinRoot.adjoinRoot_eq_top]
  apply Algebra.adjoin_le
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  apply mem_separableClosure_iff.mpr
  exact hg.of_dvd (minpoly.dvd K _ (by simp))

end ChowlaAndTwinPrimeOverFqT
