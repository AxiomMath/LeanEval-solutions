import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialTotient
import LeanEval.Chowla.ChowlaDraft.ReciprocalPolynomialBilinear

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Support lemmas for Type II reciprocal sums

Defines the Type II bilinear sum `reciprocalTypeII`, its swap symmetry and weights, and rewrites it as a sum over units.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- The literal two-factor reciprocal sum on the full original-modulus coprime support. -/
def reciprocalTypeII (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C)
    (α β : F[X] → ℂ) (s t : ℕ) : ℂ :=
  ∑' f : MonicDegree F s, ∑' g : MonicDegree F t,
    if IsCoprime (C*N) (f.val*g.val) then
      α f.val*β g.val*ψ (b*Ring.inverse (AdjoinRoot.mk C (f.val*g.val))) else 0

/-- Swapping both degree factors and weights leaves the original-support sum unchanged. -/
theorem reciprocalTypeII_swap (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C)
    (α β : F[X] → ℂ) (s t : ℕ) :
    reciprocalTypeII C N ψ b α β s t=reciprocalTypeII C N ψ b β α t s := by
  let := Fintype.ofFinite (MonicDegree F s)
  let := Fintype.ofFinite (MonicDegree F t)
  unfold reciprocalTypeII
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro f _
  simp only [mul_comm f.val g.val,mul_comm (α f.val) (β g.val)]

/-- Retain the complementary-modulus support by extending its excluded weights by zero. -/
def reciprocalTypeIIWeight (C N : F[X]) (α : F[X] → ℂ) (s : ℕ)
    (f : UnitMonicDegree C s) : ℂ :=
  if IsCoprime N f.val.val then α f.val.val else 0

omit [Finite F] in
/-- Extending by zero preserves the coefficient norm bound. -/
theorem reciprocalTypeIIWeight_norm_le (C N : F[X]) (α : F[X] → ℂ) (hα : ∀ f, ‖α f‖≤1)
    (s : ℕ) (f : UnitMonicDegree C s) : ‖reciprocalTypeIIWeight C N α s f‖≤1 := by
  unfold reciprocalTypeIIWeight
  split_ifs
  · exact hα _
  · simp

omit [Finite F] in
/-- A shell summand vanishing off the unit support may be restricted to that exact subtype. -/
theorem tsum_monic_eq_unitMonic (C : F[X]) (s : ℕ) (w : MonicDegree F s → ℂ)
    (hw : ∀ f, ¬IsUnit (AdjoinRoot.mk C f.val) → w f=0) :
    (∑' f : MonicDegree F s, w f)=∑' f : UnitMonicDegree C s, w f.val := by
  apply (tsum_subtype_eq_of_support_subset (s := {f : MonicDegree F s | IsUnit (AdjoinRoot.mk C f.val)}) ?_).symm
  intro f hf
  by_contra hn
  exact hf (hw f hn)

/-- The exact original support equals the weighted unit-conductor sum used by the fourth moment. -/
theorem reciprocalTypeII_eq_unit_sum (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C)
    (α β : F[X] → ℂ) (s t : ℕ) :
    reciprocalTypeII C N ψ b α β s t=
      ∑' f : UnitMonicDegree C s, reciprocalTypeIIWeight C N α s f*
        ∑' g : UnitMonicDegree C t, reciprocalTypeIIWeight C N β t g*
          ψ (unitMonicReciprocalPhase b f*unitMonicReciprocalPhase 1 g) := by
  have hunit {f g : F[X]} (h : IsCoprime (C*N) (f*g)) :
      IsUnit (AdjoinRoot.mk C f) ∧ IsUnit (AdjoinRoot.mk C g) := by
    have hh := (IsCoprime.mul_left_iff.mp h).1
    exact ⟨(polynomial_quotient_mk_isUnit_iff_isCoprime C f).mpr (IsCoprime.mul_right_iff.mp hh).1,
      (polynomial_quotient_mk_isUnit_iff_isCoprime C g).mpr (IsCoprime.mul_right_iff.mp hh).2⟩
  unfold reciprocalTypeII
  rw [tsum_monic_eq_unitMonic C s _ (by
    intro f hf
    have hz (g : MonicDegree F t) : ¬IsCoprime (C*N) (f.val*g.val) :=
      fun h => hf (hunit h).1
    simp only [hz,ite_false,tsum_zero])]
  apply tsum_congr
  intro f
  rw [tsum_monic_eq_unitMonic C t _ (by
    intro g hg
    exact ite_eq_right (fun h => hg (hunit h).2))]
  let := Fintype.ofFinite (UnitMonicDegree C t)
  simp only [tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hfC := (polynomial_quotient_mk_isUnit_iff_isCoprime C f.val.val).mp f.property
  have hgC := (polynomial_quotient_mk_isUnit_iff_isCoprime C g.val.val).mp g.property
  have he : IsCoprime (C*N) (f.val.val*g.val.val) ↔
      IsCoprime N f.val.val ∧ IsCoprime N g.val.val := by
    rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,IsCoprime.mul_right_iff]
    simp only [hfC,hgC,true_and,and_self]
  by_cases hfN : IsCoprime N f.val.val
  · by_cases hgN : IsCoprime N g.val.val
    · have hfg := he.mpr ⟨hfN,hgN⟩
      simp only [hfg,hfN,hgN,reciprocalTypeIIWeight,ite_true,unitMonicReciprocalPhase,
        one_mul,map_mul,Ring.inverse_mul (Or.inl f.property)]
      rw [show b*(Ring.inverse (AdjoinRoot.mk C g.val.val)*Ring.inverse (AdjoinRoot.mk C f.val.val))=
        b*Ring.inverse (AdjoinRoot.mk C f.val.val)*Ring.inverse (AdjoinRoot.mk C g.val.val) by ring]
      ring
    · have hfg : ¬IsCoprime (C*N) (f.val.val*g.val.val) := fun h => hgN (he.mp h).2
      simp only [hfg,hgN,reciprocalTypeIIWeight,ite_false,zero_mul,mul_zero]
  · have hfg : ¬IsCoprime (C*N) (f.val.val*g.val.val) := fun h => hfN (he.mp h).1
    simp only [hfg,hfN,reciprocalTypeIIWeight,ite_false,zero_mul]

end
end ChowlaAndTwinPrimeOverFqT
