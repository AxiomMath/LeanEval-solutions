module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.RRspace.Basic
public import LeanEval.Chowla.ChowlaDraft.ValuationPowerMultiplicity

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Zero multiplicities at finitely many rational places are bounded by the actual pole degree. -/
namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero BigOperators Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- A nonzero member forces its actual Riemann–Roch divisor to have nonnegative degree. -/
theorem deg_nonneg_of_nonzero_mem_RRspace {D : DivisorA k K} {H : K}
    (hH : H≠0) (hmem : H∈RRspace k K D) : 0≤ deg k K D := by
  by_contra h
  rw [RRspace_neg_deg k K (lt_of_not_ge h)] at hmem
  exact hH ((Submodule.mem_bot k).mp hmem)

omit [Algebra k K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
/-- A finite sum of singleton divisors records precisely its finite membership indicator. -/
theorem rational_zero_divisor_apply (S : Finset (PlaceA k K)) (r : ℤ) (R : PlaceA k K) :
    (∑ v ∈ S, Finsupp.single v r) R = if R∈S then r else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
      rw [Finset.sum_insert hv,Finsupp.add_apply,ih]
      by_cases hRv : R=v
      · subst R; simp [hv]
      · simp [hRv]

omit [Algebra k K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
/-- The degree of r copies of finitely many rational places is r times their cardinality. -/
theorem deg_sum_rational_zero_divisor (S : Finset (PlaceA k K))
    (hS : ∀ R∈S, placeDegree k K R=1) (r : ℤ) :
    deg k K (∑ R∈S, Finsupp.single R r) = r*(S.card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [deg_zero]
  | @insert R S hR ih =>
      rw [Finset.sum_insert hR,deg_add,deg_single,hS R (Finset.mem_insert_self _ _)]
      rw [ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))]
      simp only [Nat.cast_one,mul_one,Finset.card_insert_of_notMem hR,Nat.cast_add]
      ring

/-- Local zero bounds subtract the actual finite zero divisor from a one-point pole divisor. -/
theorem mem_RRspace_sub_rational_zero_divisor (P : PlaceA k K)
    (S : Finset (PlaceA k K)) (hP : P∉S) {D : ℤ} {r : ℕ} {H : K}
    (hmem : H∈RRspace k K (Finsupp.single P D))
    (hzero : ∀ R∈S, placeValuation k K R H≤ exp (-(r : ℤ))) :
    H∈RRspace k K (Finsupp.single P D-∑ R∈S, Finsupp.single R (r : ℤ)) := by
  intro R
  rw [Finsupp.sub_apply,rational_zero_divisor_apply]
  by_cases hR : R∈S
  · have hRP : R≠P := by intro he; exact hP (he ▸ hR)
    simpa only [ite_eq_left hR,Finsupp.single_eq_of_ne hRP,zero_sub] using hzero R hR
  · simpa only [ite_eq_right hR,sub_zero] using hmem R

/-- Actual Riemann–Roch vanishing bounds the number of rational zeros counted with multiplicity. -/
theorem bombieri_zero_pole_count (P : PlaceA k K) (hPdeg : placeDegree k K P=1)
    (S : Finset (PlaceA k K)) (hP : P∉S) (hS : ∀ R∈S, placeDegree k K R=1)
    {D : ℤ} {r : ℕ} {H : K} (hH : H≠0)
    (hmem : H∈RRspace k K (Finsupp.single P D))
    (hzero : ∀ R∈S, placeValuation k K R H≤ exp (-(r : ℤ))) :
    (r : ℤ)*(S.card : ℤ)≤ D := by
  have hm := mem_RRspace_sub_rational_zero_divisor k K P S hP hmem hzero
  have hd := deg_nonneg_of_nonzero_mem_RRspace k K hH hm
  rw [deg_sub,deg_single,hPdeg,Nat.cast_one,mul_one,
    deg_sum_rational_zero_divisor k K S hS] at hd
  omega

/-- An actual nonzero rth power vanishing at all other listed rational places gives r(N−1)≤ Qa+rb. -/
theorem bombieri_power_zero_pole_count (T : Finset (PlaceA k K))
    (hT : ∀ R∈T, placeDegree k K R=1) (P : PlaceA k K) (hP : P∈T)
    {Q r : ℕ} {a b : ℤ} {H U : K} (hH : H=U^r) (hU : U≠0)
    (hmem : H∈RRspace k K (Finsupp.single P ((Q : ℤ)*a+(r : ℤ)*b)))
    (hvan : ∀ R∈T, R≠P → placeValuation k K R U<1) :
    (r : ℤ)*((T.card : ℤ)-1)≤(Q : ℤ)*a+(r : ℤ)*b := by
  have hH0 : H≠0 := by rw [hH]; exact pow_ne_zero r hU
  have hb := bombieri_zero_pole_count k K P (hT P hP) (T.erase P)
    (Finset.notMem_erase P T) (fun R hR => hT R (Finset.mem_of_mem_erase hR)) hH0 hmem (by
      intro R hR
      rw [hH]
      exact valuation_pow_le_exp_neg_nat (placeValuation k K R)
        (hvan R (Finset.mem_of_mem_erase hR) (Finset.ne_of_mem_erase hR)) r)
  have hc : ((T.erase P).card : ℤ)+1=(T.card : ℤ) := by
    exact_mod_cast Finset.card_erase_add_one hP
  have hc' : ((T.erase P).card : ℤ)=(T.card : ℤ)-1 := by omega
  rwa [hc'] at hb

end
end ChowlaAndTwinPrimeOverFqT
