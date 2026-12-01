module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Irreducibility of Kummer polynomials from valuations

Criteria for irreducibility of `X^n - f` over a field `K` via valuations of `f`: if a family of valuations has values of `f` that are jointly primitive modulo `n`, the polynomial is irreducible; e.g. `X^6 - f` when `f` has valuation order 2 and 3 at two valuations.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial WithZero
open scoped WithZero

/-- A power relation forces divisibility of its discrete valuation orders. -/
theorem dvd_order_mul_of_pow_eq_pow {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {m d : ℕ} (hm : 0 < m) {f z : K} (hf : f ≠ 0)
    {e : ℤ} (he : v f = exp e) (hz : z^m = f^d) : (m : ℤ) ∣ (d : ℤ)*e := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hz
    exact (pow_ne_zero d hf) hz.symm
  have hvz0 : v z ≠ 0 := by simpa using hz0
  have hvz : v z = exp (log (v z)) := (exp_log hvz0).symm
  have hv := congrArg v hz
  rw [map_pow, map_pow, hvz, he, ←exp_nsmul, ←exp_nsmul] at hv
  exact ⟨log (v z), by simpa only [nsmul_eq_mul] using (exp_injective hv).symm⟩

/-- A family of valuations with jointly primitive orders proves Kummer irreducibility.
The exponent need not be prime, and no single valuation order need be coprime to it. -/
theorem kummer_irreducible_of_primitive_valuation_family {K : Type*} [Field K]
    {ι : Type*} (v : ι → Valuation K ℤᵐ⁰) (e : ι → ℤ) (m : ℕ) (hm : 0 < m)
    (f : K) (hf : f ≠ 0) (he : ∀ i, v i f = exp (e i))
    (hprimitive : ∀ d : ℕ, 0 < d → (∀ i, (m : ℤ) ∣ (d : ℤ)*e i) → m ∣ d) :
    Irreducible (X^m-C f) := by
  classical
  have hP : X^m-C f ≠ 0 := X_pow_sub_C_ne_zero hm f
  have hnunit : ¬IsUnit (X^m-C f) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hm, Nat.cast_eq_zero]
    exact hm.ne'
  obtain ⟨g, hg, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnunit hP
  suffices heq : g.natDegree = m from
    (associated_of_dvd_of_natDegree_le hgdvd hP
      (by rw [natDegree_X_pow_sub_C, heq])).irreducible hg
  have hpos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)
  have key : (Algebra.norm K (AdjoinRoot.root g))^m = f^g.natDegree := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hgdvd (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at h
    rw [←map_pow, h, ←AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hdvd : m ∣ g.natDegree := hprimitive g.natDegree hpos
    (fun i => dvd_order_mul_of_pow_eq_pow (v i) hm hf (he i) key)
  exact ((natDegree_le_of_dvd hgdvd hP).trans_eq natDegree_X_pow_sub_C).antisymm
    (Nat.le_of_dvd hpos hdvd)

/-- Orders two and three together suffice for degree six, though neither alone is coprime to six. -/
theorem kummer_irreducible_six_of_orders_two_three {K : Type*} [Field K]
    (v w : Valuation K ℤᵐ⁰) (f : K) (hf : f ≠ 0)
    (hv : v f = exp 2) (hw : w f = exp 3) : Irreducible (X^6-C f) := by
  apply kummer_irreducible_of_primitive_valuation_family
    (fun i : Bool => if i then w else v) (fun i : Bool => if i then 3 else 2) 6 (by omega) f hf
  · intro i
    cases i <;> simp [hv, hw]
  · intro d hd h
    have h2 := h false
    have h3 := h true
    simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3
    have h1 : (6 : ℤ) ∣ (d : ℤ) := by
      omega
    exact Int.natCast_dvd_natCast.mp h1

end ChowlaAndTwinPrimeOverFqT
