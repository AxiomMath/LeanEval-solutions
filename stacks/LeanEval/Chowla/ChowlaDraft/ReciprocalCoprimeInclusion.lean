import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalMonicShell

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Coprimality inclusion-exclusion for reciprocal shells

Replaces the coprimality indicator by a Möbius sum over divisors, giving `reciprocalMonicShellCoprime_inclusion`: coprime-restricted reciprocal shell sums are combinations of ordinary shell sums.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- Restrict a finite complex sum to a predicate. -/
theorem tsum_ite_eq_subtype_complex {A : Type*} [Finite A] (p : A → Prop)
    [DecidablePred p] (w : A → ℂ) :
    (∑' x : A, if p x then w x else 0) = ∑' x : {x : A // p x}, w x.val := by
  let := Fintype.ofFinite A
  simp only [tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by simp) w

/-- Coprimality with a fixed modulus has its exact Möbius divisor expansion. -/
theorem coprime_indicator_eq_moebius_divisors {N : F[X]} (hN : N.Monic) (f : F[X]) :
    (if IsCoprime N f then (1 : ℂ) else 0) =
      ∑' D : monicDivisors N, if D.val∣f then (moebius D.val : ℂ) else 0 := by
  have hG : (gcd N f).Monic := monic_gcd_of_left_ne_zero hN.ne_zero
  let e : {D : monicDivisors N // D.val∣f} ≃ monicDivisors (gcd N f) :=
    { toFun := fun D => ⟨D.val.val,D.val.prop.1,dvd_gcd D.val.prop.2 D.prop⟩
      invFun := fun D => ⟨⟨D.val,D.prop.1,dvd_trans D.prop.2 (gcd_dvd_left N f)⟩,dvd_trans D.prop.2 (gcd_dvd_right N f)⟩
      left_inv := fun D => rfl
      right_inv := fun D => rfl }
  have hg : gcd N f=1 ↔ IsCoprime N f := by
    constructor
    · intro h
      apply IsRelPrime.isCoprime
      intro D hDN hDf
      exact isUnit_of_dvd_one (h ▸ dvd_gcd hDN hDf)
    · intro h
      exact hG.isUnit_iff.mp (h.isRelPrime (gcd_dvd_left N f) (gcd_dvd_right N f))
  let := (finite_monicDivisors hG.ne_zero).fintype
  let := (finite_monicDivisors hN.ne_zero).fintype
  have hs : (∑' D : monicDivisors (gcd N f), (moebius D.val : ℂ)) =
      if gcd N f=1 then 1 else 0 := by
    have hz := tsum_moebius_monicDivisors hG
    simp only [tsum_fintype] at hz ⊢
    split_ifs with h
    · rw [ite_eq_left h] at hz
      exact_mod_cast hz
    · rw [ite_eq_right h] at hz
      exact_mod_cast hz
  simp only [hg] at hs
  calc
    _ = ∑' D : monicDivisors (gcd N f), (moebius D.val : ℂ) := hs.symm
    _ = ∑' D : {D : monicDivisors N // D.val∣f}, (moebius D.val.val : ℂ) :=
      (e.tsum_eq (fun D => (moebius D.val : ℂ))).symm
    _ = _ := (tsum_ite_eq_subtype_complex (fun D : monicDivisors N => D.val∣f)
      (fun D => (moebius D.val : ℂ))).symm

/-- Multiples of a monic polynomial form a smaller monic shell. -/
theorem tsum_monic_dvd_weight_eq {D : F[X]} (hD : D.Monic) {r : ℕ}
    (hr : D.natDegree≤ r) (w : F[X] → ℂ) :
    (∑' f : MonicDegree F r, if D∣f.val then w f.val else 0) =
      ∑' g : MonicDegree F (r-D.natDegree), w (g.val*D) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left]
  calc
    _ = ∑' f : {f : MonicDegree F (D.natDegree+k) // D∣f.val}, w f.val.val :=
      tsum_ite_eq_subtype_complex (fun f : MonicDegree F (D.natDegree+k) => D∣f.val) (fun f => w f.val)
    _ = _ := by
      let E : MonicDegree F k ≃ {f : MonicDegree F (D.natDegree+k) // D∣f.val} :=
        (monicDegreeAffineProgressionEquiv (a := (0 : F[X])) hD (d := k) (by simp)).trans
          (Equiv.subtypeEquivRight (fun f => by simp only [sub_zero]))
      have he : (∑' g : MonicDegree F k, w (0+g.val*D)) =
          ∑' f : {f : MonicDegree F (D.natDegree+k) // D∣f.val}, w f.val.val :=
        E.tsum_eq (fun f => w f.val.val)
      simpa only [zero_add] using he.symm

omit [Finite F] in
/-- A divisor with degree beyond the shell contributes nothing. -/
theorem tsum_monic_dvd_weight_eq_zero {D : F[X]} {r : ℕ}
    (hr : r< D.natDegree) (w : F[X] → ℂ) :
    (∑' f : MonicDegree F r, if D∣f.val then w f.val else 0) = 0 := by
  calc
    _ = ∑' _f : MonicDegree F r, (0 : ℂ) := by
      apply tsum_congr
      intro f
      have hn : ¬D∣f.val := fun h => (not_le_of_gt hr)
        ((natDegree_le_of_dvd h f.prop.1.ne_zero).trans_eq f.prop.2)
      simp only [hn,ite_false]
    _ = 0 := tsum_zero

/-- The shell keeps coprimality with the original product modulus. -/
def reciprocalMonicShellCoprime (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ)
    (b : AdjoinRoot C) (r : ℕ) : ℂ :=
  ∑' f : MonicDegree F r, if IsCoprime (C*N) f.val then
    ψ (b*Ring.inverse (AdjoinRoot.mk C f.val)) else 0

/-- Separate the original modulus into its active and omitted factors, exactly. -/
theorem reciprocalMonicShellCoprime_eq_divisor_sum {C N : F[X]} (hN : N.Monic)
    (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C) (r : ℕ) :
    reciprocalMonicShellCoprime C N ψ b r =
      ∑' D : monicDivisors N, (moebius D.val : ℂ)*
        ∑' f : MonicDegree F r, if D.val∣f.val then
          (if IsUnit (AdjoinRoot.mk C f.val) then ψ (b*Ring.inverse (AdjoinRoot.mk C f.val)) else 0)
          else 0 := by
  let := (finite_monicDivisors hN.ne_zero).fintype
  let := Fintype.ofFinite (MonicDegree F r)
  have hc (f : F[X]) : IsCoprime (C*N) f ↔ IsUnit (AdjoinRoot.mk C f) ∧ IsCoprime N f := by
    have hu : IsUnit (AdjoinRoot.mk C f) ↔ IsCoprime C f :=
      polynomial_quotient_mk_isUnit_iff_isCoprime C f
    rw [hu]
    exact IsCoprime.mul_left_iff
  unfold reciprocalMonicShellCoprime
  simp only [tsum_fintype]
  calc
    _ = ∑ f : MonicDegree F r,
        (if IsCoprime N f.val then (1 : ℂ) else 0)*
          (if IsUnit (AdjoinRoot.mk C f.val) then ψ (b*Ring.inverse (AdjoinRoot.mk C f.val)) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [hc]
      split_ifs <;> simp_all
    _ = _ := by
      simp_rw [coprime_indicator_eq_moebius_divisors hN,tsum_fintype,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs <;> ring

/-- Removing a fixed divisor rescales the reciprocal coefficient by a unit. -/
theorem reciprocalMonicShell_divisor {C D : F[X]} (hD : D.Monic)
    (hCD : IsCoprime C D) (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C)
    {r : ℕ} (hr : D.natDegree≤ r) :
    (∑' f : MonicDegree F r, if D∣f.val then
      (if IsUnit (AdjoinRoot.mk C f.val) then ψ (b*Ring.inverse (AdjoinRoot.mk C f.val)) else 0)
      else 0) = reciprocalMonicShell C ψ (b*Ring.inverse (AdjoinRoot.mk C D)) (r-D.natDegree) := by
  rw [tsum_monic_dvd_weight_eq hD hr (fun f => if IsUnit (AdjoinRoot.mk C f) then ψ (b*Ring.inverse (AdjoinRoot.mk C f)) else 0)]
  have hU : IsUnit (AdjoinRoot.mk C D) := (polynomial_quotient_mk_isUnit_iff_isCoprime C D).mpr hCD
  unfold reciprocalMonicShell
  apply tsum_congr
  intro g
  rw [map_mul]
  have he : IsUnit (AdjoinRoot.mk C g.val*AdjoinRoot.mk C D) ↔ IsUnit (AdjoinRoot.mk C g.val) := by
    rw [IsUnit.mul_iff]
    simp only [hU,and_true]
  simp only [he,Ring.inverse_mul (Or.inr hU),←mul_assoc]

/-- Inclusion-exclusion preserves all original-modulus restrictions and unit coefficients.
No squarefreeness of the omitted factor is required. -/
theorem reciprocalMonicShellCoprime_inclusion {C N : F[X]} (hN : N.Monic)
    (hCN : IsCoprime C N) (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C) (r : ℕ) :
    reciprocalMonicShellCoprime C N ψ b r =
      ∑' D : monicDivisors N, if D.val.natDegree≤ r then
        (moebius D.val : ℂ)*reciprocalMonicShell C ψ
          (b*Ring.inverse (AdjoinRoot.mk C D.val)) (r-D.val.natDegree) else 0 := by
  rw [reciprocalMonicShellCoprime_eq_divisor_sum hN]
  apply tsum_congr
  intro D
  by_cases hr : D.val.natDegree≤ r
  · rw [ite_eq_left hr,reciprocalMonicShell_divisor D.prop.1
      (hCN.of_isCoprime_of_dvd_right D.prop.2) ψ b hr]
  · rw [ite_eq_right hr,tsum_monic_dvd_weight_eq_zero (lt_of_not_ge hr)
      (fun f => if IsUnit (AdjoinRoot.mk C f) then ψ (b*Ring.inverse (AdjoinRoot.mk C f)) else 0),mul_zero]

end
end ChowlaAndTwinPrimeOverFqT
