import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.VaughanCoefficients

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Divisor reindexing for the Vaughan identity

Associativity of the finite monic divisor convolution and the pointwise complex Vaughan identity grouped into Type I and Type II coefficients.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F]

/-- A conditional `tsum` over a finite type equals the sum over the subtype of the predicate. -/
private theorem tsum_ite_subtype {A : Type*} [Finite A] (p : A → Prop)
    [DecidablePred p] (w : A → ℂ) :
    (∑' x : A, if p x then w x else 0) = ∑' x : {x : A // p x}, w x.val := by
  let := Fintype.ofFinite A
  simp only [tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by simp) w

/-- A pair of monic divisors whose product divides f is a divisor and one of its divisors. -/
def monicDivisorPairProductEquiv (f : F[X]) :
    {gh : monicDivisors f × monicDivisors f // gh.1.val*gh.2.val∣f} ≃
      ((x : monicDivisors f) × monicDivisors x.val) where
  toFun gh := ⟨⟨gh.val.1.val*gh.val.2.val,gh.val.1.prop.1.mul gh.val.2.prop.1,gh.prop⟩,
    ⟨gh.val.1.val,gh.val.1.prop.1,dvd_mul_right _ _⟩⟩
  invFun xg := ⟨(⟨xg.2.val,xg.2.prop.1,xg.2.prop.2.trans xg.1.prop.2⟩,
    ⟨(monicDivisorComplement xg.1.prop.1 xg.2).val,(monicDivisorComplement xg.1.prop.1 xg.2).prop.1,
      (monicDivisorComplement xg.1.prop.1 xg.2).prop.2.trans xg.1.prop.2⟩),
    (mul_monicDivisorComplement xg.1.prop.1 xg.2).dvd.trans xg.1.prop.2⟩
  left_inv gh := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (gh.val.1.val*gh.val.2.val)/gh.val.1.val=gh.val.2.val
      exact (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ gh.val.1.prop.1.ne_zero
        (dvd_mul_right gh.val.1.val gh.val.2.val)).mpr rfl
  right_inv xg := by
    have hx : (⟨xg.2.val*(monicDivisorComplement xg.1.prop.1 xg.2).val,
        xg.2.prop.1.mul (monicDivisorComplement xg.1.prop.1 xg.2).prop.1,
        (mul_monicDivisorComplement xg.1.prop.1 xg.2).dvd.trans xg.1.prop.2⟩ : monicDivisors f) = xg.1 :=
      Subtype.ext (mul_monicDivisorComplement xg.1.prop.1 xg.2)
    apply Sigma.ext hx
    apply (Subtype.heq_iff_coe_eq (fun a => by
      change (a.Monic ∧ a∣xg.2.val*(monicDivisorComplement xg.1.prop.1 xg.2).val) ↔
        (a.Monic ∧ a∣xg.1.val)
      rw [mul_monicDivisorComplement])).mpr
    rfl

/-- Associativity of the finite monic divisor convolution, in an arbitrary complex weight. -/
theorem tsum_divisor_pairs_eq_product_divisors {f : F[X]} (hf : f.Monic)
    (W : F[X] → F[X] → ℂ) :
    (∑' g : monicDivisors f, ∑' h : monicDivisors f,
      if g.val*h.val∣f then W g.val h.val else 0) =
      ∑' x : monicDivisors f, ∑' g : monicDivisors x.val, W g.val (x.val/g.val) := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  let : ∀ x : monicDivisors f, Fintype (monicDivisors x.val) :=
    fun x => @Fintype.ofFinite _ (finite_monicDivisors_of_ne_zero x.prop.1.ne_zero)
  calc
    _ = ∑' gh : monicDivisors f × monicDivisors f,
        if gh.1.val*gh.2.val∣f then W gh.1.val gh.2.val else 0 := by
      simp only [tsum_fintype,Fintype.sum_prod_type]
    _ = ∑' gh : {gh : monicDivisors f × monicDivisors f // gh.1.val*gh.2.val∣f},
        W gh.val.1.val gh.val.2.val := tsum_ite_subtype _ _
    _ = ∑' xg : (x : monicDivisors f) × monicDivisors x.val, W xg.2.val (xg.1.val/xg.2.val) :=
      ((monicDivisorPairProductEquiv f).symm.tsum_eq
        (fun gh => W gh.val.1.val gh.val.2.val)).symm
    _ = _ := by simp only [tsum_fintype,Fintype.sum_sigma]

/-- One row of a divisor-pair sum uses divisors of the complementary factor. -/
theorem tsum_divisor_pair_row_eq_complement {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) (W : F[X] → ℂ) :
    (∑' h : monicDivisors f, if g.val*h.val∣f then W h.val else 0) =
      ∑' h : monicDivisors (f/g.val), W h.val := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  calc
    _ = ∑' h : {h : monicDivisors f // g.val*h.val∣f}, W h.val.val := tsum_ite_subtype _ _
    _ = _ := (monicProductDivisorFiberEquiv hf g).tsum_eq (fun h => W h.val)

/-- Pointwise complex Vaughan identity grouped by the Type I and Type II coefficients. -/
theorem moebius_vaughan_coefficients {f : F[X]} (hf : f.Monic) {U : ℕ}
    (hU : U< f.natDegree) :
    (moebius f : ℂ) =
      -(∑' x : monicDivisors f, vaughanShortCoefficient U x.val)+
        ∑' x : monicDivisors f, if U< x.val.natDegree then
          (moebius x.val : ℂ)*vaughanLongCoefficient U (f/x.val) else 0 := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have hs : (∑' g : monicDivisors f, ∑' h : monicDivisors f,
      if g.val.natDegree≤ U ∧ h.val.natDegree≤ U ∧ g.val*h.val∣f then
        (moebius g.val : ℂ)*(moebius h.val : ℂ) else 0) =
      ∑' x : monicDivisors f, vaughanShortCoefficient U x.val := by
    unfold vaughanShortCoefficient
    rw [←tsum_divisor_pairs_eq_product_divisors hf
      (fun g h => if g.natDegree≤ U ∧ h.natDegree≤ U then (moebius g : ℂ)*(moebius h : ℂ) else 0)]
    apply tsum_congr
    intro g
    apply tsum_congr
    intro h
    split_ifs <;> simp_all
  have hl : (∑' g : monicDivisors f, ∑' h : monicDivisors f,
      if U< g.val.natDegree ∧ U< h.val.natDegree ∧ g.val*h.val∣f then
        (moebius g.val : ℂ)*(moebius h.val : ℂ) else 0) =
      ∑' g : monicDivisors f, if U< g.val.natDegree then
        (moebius g.val : ℂ)*vaughanLongCoefficient U (f/g.val) else 0 := by
    apply tsum_congr
    intro g
    by_cases hg : U< g.val.natDegree
    · simp only [hg,true_and,ite_true]
      calc
        _ = ∑' h : monicDivisors f, if g.val*h.val∣f then
            (moebius g.val : ℂ)*(if U< h.val.natDegree then (moebius h.val : ℂ) else 0) else 0 := by
          apply tsum_congr
          intro h
          split_ifs <;> simp_all
        _ = _ := by
          rw [tsum_divisor_pair_row_eq_complement hf g
            (fun h => (moebius g.val : ℂ)*(if U< h.natDegree then (moebius h : ℂ) else 0))]
          let := finite_monicDivisors_of_ne_zero (monicDivisorComplement hf g).prop.1.ne_zero
          simp only [vaughanLongCoefficient,tsum_mul_left]
    · simp only [hg,false_and,ite_false,tsum_zero]
  have he := moebius_vaughan_identity hf U U (by simpa using hU)
  have he' := congrArg (fun z : ℤ => (z : ℂ)) he
  simp only [tsum_fintype,Int.cast_add,Int.cast_neg,Int.cast_sum,Int.cast_mul,
    Int.cast_zero,apply_ite] at he'
  rw [←hs,←hl]
  simpa only [tsum_fintype] using he'

end
end ChowlaAndTwinPrimeOverFqT
