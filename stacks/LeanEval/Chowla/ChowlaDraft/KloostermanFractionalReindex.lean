import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.ReciprocalFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Fractional linear reindexing of Kloosterman sums

A fractional linear change of variable identifies the punctured lines and rewrites the complete Kloosterman sum as a sum over monic degree-one polynomials.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

/-- A fractional linear change of variables identifies the two punctured lines. -/
def kloostermanFractionalEquiv :
    {x : K // x≠0 ∧ x+1≠0} ≃ {u : Kˣ // u≠1} where
  toFun x := ⟨Units.mk0 ((x.val+1)/x.val) (div_ne_zero x.property.2 x.property.1), by
    intro h
    have he : (x.val+1)/x.val=1 := congrArg (fun u : Kˣ => (u : K)) h
    have hh := (div_eq_iff x.property.1).mp he
    simp at hh⟩
  invFun u := ⟨1/((u.val : K)-1), by
    have hu : (u.val : K)≠1 := by intro h; exact u.property (Units.ext h)
    have hu1 : (u.val : K)-1≠0 := sub_ne_zero.mpr hu
    refine ⟨one_div_ne_zero hu1, ?_⟩
    intro h
    have he : (1/((u.val : K)-1)+1)*((u.val : K)-1)=(u.val : K) := by
      field_simp
      ring
    rw [h,zero_mul] at he
    exact u.val.ne_zero he.symm⟩
  left_inv x := by
    apply Subtype.ext
    change 1/((x.val+1)/x.val-1)=x.val
    field_simp [x.property.1]
    ring
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    have hu : (u.val : K)≠1 := by intro h; exact u.property (Units.ext h)
    change (1/((u.val : K)-1)+1)/(1/((u.val : K)-1))=(u.val : K)
    field_simp
    ring

/-- The phase identity includes the constant introduced by the change of variables. -/
theorem kloosterman_fractional_phase (a b x : K) (hx : x≠0) (hx1 : x+1≠0) :
    a*((x+1)/x)+b*((x+1)/x)⁻¹ = a+b+(a/x-b/(x+1)) := by
  field_simp
  ring

/-- Parameterize monic linear polynomials by their unique root. -/
def monicDegreeOneRootEquiv : K ≃ MonicDegree K 1 where
  toFun x := ⟨Polynomial.X-Polynomial.C x,Polynomial.monic_X_sub_C x,
    Polynomial.natDegree_X_sub_C x⟩
  invFun f := -f.val.coeff 0
  left_inv x := by simp
  right_inv f := by
    apply Subtype.ext
    simpa only [Polynomial.C_neg,sub_neg_eq_add] using
      (f.property.1.eq_X_add_C f.property.2).symm

variable [Fintype K]

/-- A monic degree-one character coefficient is the sum over its linear roots. -/
theorem tsum_monicDegree_one_eq_sum (w : K[X] → ℂ) :
    (∑' f : MonicDegree K 1, w f.val) = ∑ x : K, w (Polynomial.X-Polynomial.C x) := by
  let := Fintype.ofFinite (MonicDegree K 1)
  rw [tsum_fintype]
  exact (monicDegreeOneRootEquiv.sum_comp (fun f : MonicDegree K 1 => w f.val)).symm

/-- The missing unit value u=1 is exactly the extra constant coefficient. -/
theorem completeKloostermanSum_fractional (ψ : AddChar K ℂ) (a b : K) :
    completeKloostermanSum ψ b a = ψ (a+b)*
      (1+∑ x : K, if x≠0 ∧ x≠-1 then ψ (a/x-b/(x+1)) else 0) := by
  have hs : (∑ x : K, if x≠0 ∧ x≠-1 then ψ (a/x-b/(x+1)) else 0) =
      ∑ x : {x : K // x≠0 ∧ x+1≠0}, ψ (a/x.val-b/(x.val+1)) := by
    calc
      _ = ∑ x : K, if x≠0 ∧ x+1≠0 then ψ (a/x-b/(x+1)) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [ne_eq,add_eq_zero_iff_eq_neg]
      _ = _ := by
        rw [←Finset.sum_filter]
        exact Finset.sum_subtype _ (by intro x; simp) _
  rw [hs,completeKloostermanSum,Fintype.sum_eq_add_sum_subtype_ne _ (1 : Kˣ)]
  simp only [inv_one,Units.val_one,mul_one]
  rw [show b+a=a+b by ring,mul_add,mul_one,Finset.mul_sum]
  congr 1
  rw [←kloostermanFractionalEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change ψ (b*((x.val+1)/x.val)⁻¹+a*((x.val+1)/x.val)) = _
  rw [add_comm,kloosterman_fractional_phase a b x.val x.property.1 x.property.2,
    AddChar.map_add_eq_mul]

/-- The additive constant has unit complex norm, so the fractional transport is lossless. -/
theorem norm_completeKloostermanSum_fractional (ψ : AddChar K ℂ) (a b : K) :
    ‖completeKloostermanSum ψ b a‖ =
      ‖1+∑ x : K, if x≠0 ∧ x≠-1 then ψ (a/x-b/(x+1)) else 0‖ := by
  rw [completeKloostermanSum_fractional,norm_mul,AddChar.norm_apply,one_mul]

end
end ChowlaAndTwinPrimeOverFqT
