module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerCover
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceResidue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Finiteness of rational places of a Kummer cover

Shows `kummer_finite_rational_places`: the Kummer cover `KummerCover D` of the affine line over a finite field has only finitely many places of degree one (rational places).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial FunctionField FunctionField.Chart
open scoped WithZero
noncomputable section
variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] (D : KummerCoverData k ι)

/-- A rational place kills the q-Frobenius difference of every integral local function. -/
private theorem kummer_rational_frobenius_lt_one (P : PlaceA k (KummerCover D))
    (hP : placeDegree k (KummerCover D) P=1) (x : KummerCover D)
    (hx : placeValuation k (KummerCover D) P x ≤ 1) :
    placeValuation k (KummerCover D) P (x^Nat.card k-x)<1 := by
  let v := placeValuation k (KummerCover D) P
  let z : v.valuationSubring := ⟨x,hx⟩
  let := Fintype.ofFinite (IsLocalRing.ResidueField v.valuationSubring)
  have hc : Nat.card k = Fintype.card (IsLocalRing.ResidueField v.valuationSubring) := by
    rw [←Nat.card_eq_fintype_card]
    exact (card_rational_placeValuation_residue k (KummerCover D) P hP).symm
  have hzero : IsLocalRing.residue v.valuationSubring (z^Nat.card k-z)=0 := by
    rw [map_sub,map_pow,hc,FiniteField.pow_card,sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff _).mp hzero
  exact v.mem_maximalIdeal_iff.mp hm

/-- Over every finite ground field, the actual Kummer curve has finitely many rational places.
They lie in the supports of the two nonzero functions X and X^q-X. -/
theorem kummer_finite_rational_places :
    {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.Finite := by
  classical
  let := Fintype.ofFinite k
  let x : KummerCover D := algebraMap k[X] _ X
  have hi : Function.Injective (algebraMap k[X] (KummerCover D)) := by
    rw [IsScalarTower.algebraMap_eq k[X] (RatFunc k) (KummerCover D)]
    exact (algebraMap (RatFunc k) (KummerCover D)).injective.comp
      (IsFractionRing.injective k[X] (RatFunc k))
  have hx : x ≠ 0 := by
    exact fun h => X_ne_zero (hi (by simpa [x] using h))
  have hq : 1 < Nat.card k := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := k)
  have hf : x^Nat.card k-x ≠ 0 := by
    intro h
    have hp : (X : k[X])^Nat.card k=X := by
      apply hi
      simpa only [map_pow] using sub_eq_zero.mp h
    have hd := congrArg Polynomial.natDegree hp
    simp only [natDegree_X_pow,natDegree_X] at hd
    omega
  let A := principalDivisorA k (KummerCover D) (Additive.ofMul (Units.mk0 x hx))
  let B := principalDivisorA k (KummerCover D) (Additive.ofMul (Units.mk0 (x^Nat.card k-x) hf))
  apply (A.support.finite_toSet.union B.support.finite_toSet).subset
  intro P hP
  by_contra h
  have hab : A P=0 ∧ B P=0 := by
    simpa only [Set.mem_union,Finset.mem_coe,Finsupp.mem_support_iff,not_or,not_not] using h
  obtain ⟨ha,hb⟩ := hab
  have hxa : placeValuation k (KummerCover D) P x=1 := by
    have hv := placeValuation_eq_exp_neg_principalDivisor k (KummerCover D)
      (Additive.ofMul (Units.mk0 x hx)) P
    change placeValuation k (KummerCover D) P x=WithZero.exp (-(A P)) at hv
    simpa only [ha,neg_zero,WithZero.exp_zero] using hv
  have hfb : placeValuation k (KummerCover D) P (x^Nat.card k-x)=1 := by
    have hv := placeValuation_eq_exp_neg_principalDivisor k (KummerCover D)
      (Additive.ofMul (Units.mk0 (x^Nat.card k-x) hf)) P
    change placeValuation k (KummerCover D) P (x^Nat.card k-x)=WithZero.exp (-(B P)) at hv
    simpa only [hb,neg_zero,WithZero.exp_zero] using hv
  have hv := kummer_rational_frobenius_lt_one D P hP x hxa.le
  rw [hfb] at hv
  exact lt_irrefl _ hv

end
end ChowlaAndTwinPrimeOverFqT
