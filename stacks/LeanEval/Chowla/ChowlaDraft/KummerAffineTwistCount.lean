module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffineCoordinates
public import LeanEval.Chowla.ChowlaDraft.KummerTwistFibers

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Twist counts for Kummer covers

Unit scalar twists of Kummer cover data, and the bound of the regular-locus twist count by the number of affine points of the untwisted cover.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial
open scoped BigOperators
variable {k ι : Type*} [Field k] [Fintype ι]

/-- The same genuine tame cover with a unit scalar twist. -/
def KummerCoverData.unitTwist (D : KummerCoverData k ι) (t : kˣ) : KummerCoverData k ι :=
  {D with twist := (t : k)*D.twist, twist_ne_zero := mul_ne_zero t.ne_zero D.twist_ne_zero}

/-- A unit twist leaves the degree `m` unchanged. -/
@[simp] theorem KummerCoverData.unitTwist_m (D : KummerCoverData k ι) (t : kˣ) :
    (D.unitTwist t).m=D.m := rfl

/-- A unit twist leaves the exponents unchanged. -/
@[simp] theorem KummerCoverData.unitTwist_exponent (D : KummerCoverData k ι) (t : kˣ) :
    (D.unitTwist t).exponent=D.exponent := rfl

/-- A unit twist multiplies the right-hand side evaluation by the twist. -/
@[simp] theorem KummerCoverData.unitTwist_rhs_eval (D : KummerCoverData k ι) (t : kˣ) (x : k) :
    (D.unitTwist t).rhsPolynomial.eval x=(t : k)*D.rhsPolynomial.eval x := by
  simp only [KummerCoverData.rhsPolynomial,unitTwist,eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X]
  exact mul_assoc _ _ _

/-- All listed branch roots are excluded, including roots with inactive exponent zero. -/
abbrev KummerRegularBase (D : KummerCoverData k ι) := {x : k // x ∉ Set.range D.point}

/-- The actual right-hand side is a unit on the full root-exclusion locus. -/
def kummerRegularValue (D : KummerCoverData k ι) (x : KummerRegularBase D) : kˣ :=
  Units.mk0 (D.rhsPolynomial.eval x) (by
    simp only [KummerCoverData.rhsPolynomial,eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X]
    apply mul_ne_zero D.twist_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply pow_ne_zero
    exact sub_ne_zero.mpr (fun h => x.property ⟨i,h.symm⟩))

/-- Actual regular-locus twist solutions inject into the actual affine solutions. -/
def kummerRegularTwistEmbedding (D : KummerCoverData k ι) (t : kˣ) :
    {xy : KummerRegularBase D × kˣ // xy.2^D.m=t*kummerRegularValue D xy.1} ↪
      KummerAffinePoint (D.unitTwist t) where
  toFun z := ⟨((z.val.1 : k),(z.val.2 : k)),by
    rw [KummerCoverData.unitTwist_rhs_eval]
    exact mul_ne_zero t.ne_zero (kummerRegularValue D z.val.1).ne_zero,by
    have h := congrArg (fun u : kˣ => (u : k)) z.property
    simpa only [Units.val_pow_eq_pow_val,Units.val_mul,KummerCoverData.unitTwist_m,
      KummerCoverData.unitTwist_rhs_eval,kummerRegularValue,Units.val_mk0] using h⟩
  inj' z w h := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : KummerAffinePoint (D.unitTwist t) => z.val.1) h)
    · exact Units.ext (congrArg (fun z : KummerAffinePoint (D.unitTwist t) => z.val.2) h)

/-- The literal regular-locus twist count is bounded by the actual affine count. -/
theorem kummerRegularTwistCount_le [Finite k] (D : KummerCoverData k ι) (t : kˣ) :
    kummerTwistCount k D.m (kummerRegularValue D) t ≤ Nat.card (KummerAffinePoint (D.unitTwist t)) :=
  Nat.card_le_card_of_injective (kummerRegularTwistEmbedding D t)
    (kummerRegularTwistEmbedding D t).injective

/-- The full root-exclusion locus has exactly q minus the number of distinct listed roots. -/
theorem card_kummerRegularBase [Finite k] (D : KummerCoverData k ι) :
    Nat.card (KummerRegularBase D)=Nat.card k-Fintype.card ι := by
  classical
  let := Fintype.ofFinite k
  let := Fintype.ofFinite (Set.range D.point)
  let := Fintype.ofFinite (KummerRegularBase D)
  have h := Fintype.card_subtype_compl (fun x : k => x ∈ Set.range D.point)
  have hcard : Fintype.card (Set.range D.point)=Fintype.card ι :=
    (Fintype.card_congr (Equiv.ofInjective D.point D.point_injective)).symm
  simpa only [Nat.card_eq_fintype_card,hcard] using h
end
end ChowlaAndTwinPrimeOverFqT
