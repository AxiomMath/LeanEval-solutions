module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MobiusDivisorSum
public import LeanEval.Chowla.ChowlaDraft.QuadraticConductorFactorization
public import LeanEval.Chowla.ChowlaDraft.ShortCharacterSums
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Inclusion-exclusion for imprimitive quadratic characters

Expresses a short sum of an imprimitive quadratic character as a Möbius-weighted sum over divisors of the inactive modulus of sums of the primitive character (`quadraticShortCharacterSum_conductor_inclusion`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
variable {F : Type*} [Field F] [Fintype F]

/-- Restriction to a predicate is the exact subtype sum, for integer weights. -/
theorem tsum_ite_eq_subtype_int {A : Type*} [Finite A] (p : A → Prop) (w : A → ℤ) :
    (∑' x : A, if p x then w x else 0) = ∑' x : {x : A // p x}, w x.val := by
  let := Fintype.ofFinite A
  simp only [tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by simp) w

/-- Exact integer-valued coprimality inclusion-exclusion over all monic divisors. -/
theorem coprime_indicator_eq_moebius_divisors_int {D : F[X]} (hD : D.Monic) (f : F[X]) :
    (if IsCoprime D f then (1 : ℤ) else 0) =
      ∑' d : monicDivisors D, if d.val ∣ f then moebius d.val else 0 := by
  have hG : (gcd D f).Monic := monic_gcd_of_left_ne_zero hD.ne_zero
  let e : {d : monicDivisors D // d.val ∣ f} ≃ monicDivisors (gcd D f) :=
    { toFun := fun d => ⟨d.val.val, d.val.prop.1, dvd_gcd d.val.prop.2 d.prop⟩
      invFun := fun d => ⟨⟨d.val, d.prop.1, d.prop.2.trans (gcd_dvd_left D f)⟩,
        d.prop.2.trans (gcd_dvd_right D f)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hg : gcd D f=1 ↔ IsCoprime D f := by
    constructor
    · intro h
      apply IsRelPrime.isCoprime
      intro d hdD hdf
      exact isUnit_of_dvd_one (h ▸ dvd_gcd hdD hdf)
    · intro h
      exact hG.isUnit_iff.mp (h.isRelPrime (gcd_dvd_left D f) (gcd_dvd_right D f))
  let := (finite_monicDivisors hD.ne_zero).fintype
  calc
    _ = ∑' d : monicDivisors (gcd D f), moebius d.val := by
      rw [tsum_moebius_monicDivisors hG]
      simp only [hg]
    _ = ∑' d : {d : monicDivisors D // d.val∣f}, moebius d.val.val :=
      (e.tsum_eq (fun d => moebius d.val)).symm
    _ = _ := (tsum_ite_eq_subtype_int (fun d : monicDivisors D => d.val∣f)
      (fun d => moebius d.val)).symm

/-- The principal quotient character is exactly the Möbius coprimality indicator. -/
theorem principal_quotient_eq_moebius_divisors {D : F[X]} (hD : D.Monic) (f : F[X]) :
    (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℤ) (Ideal.Quotient.mk _ f) =
      ∑' d : monicDivisors D, if d.val ∣ f then moebius d.val else 0 := by
  rw [← coprime_indicator_eq_moebius_divisors_int hD]
  split_ifs with h
  · exact MulChar.one_apply ((isUnit_mk_iff_isCoprime hD f).mpr h)
  · exact MulChar.map_nonunit _ (by simpa only [isUnit_mk_iff_isCoprime hD f] using h)

/-- A proven character factorization yields exact inclusion-exclusion, with every divisor retained. -/
theorem quadraticShortCharacterSum_eq_moebius_sum_of_factorization
    {E C D : F[X]} (hD : D.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ)
    (χC : MulChar (F[X] ⧸ Ideal.span {C}) ℤ)
    (hfactor : ∀ f : F[X], χ (Ideal.Quotient.mk (Ideal.span {E}) f) =
      χC (Ideal.Quotient.mk (Ideal.span {C}) f) *
        (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℤ) (Ideal.Quotient.mk _ f))
    (a : F[X]) (t : ℕ) :
    quadraticShortCharacterSum F E χ a t =
      ∑' d : monicDivisors D, moebius d.val *
        ∑' s : {s : degreeLT F t // d.val ∣ a+s.val},
          χC (Ideal.Quotient.mk (Ideal.span {C}) (a+s.val.val)) := by
  let : Finite (degreeLT F t) := Finite.of_equiv (Fin t → F) (degreeLTEquiv F t).toEquiv.symm
  let := Fintype.ofFinite (degreeLT F t)
  let := (finite_monicDivisors hD.ne_zero).fintype
  unfold quadraticShortCharacterSum
  simp_rw [hfactor, principal_quotient_eq_moebius_divisors hD, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have he := tsum_ite_eq_subtype_int (fun s : degreeLT F t => d.val ∣ a+s.val)
    (fun s => moebius d.val * χC (Ideal.Quotient.mk (Ideal.span {C}) (a+s.val)))
  simp only [tsum_fintype] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> ring

/-- Actual quadratic characters reduce to their actual primitive active conductor exactly. -/
theorem quadraticShortCharacterSum_conductor_inclusion
    (hF : ringChar F ≠ 2) {E : F[X]} (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (a : F[X]) (t : ℕ) :
    quadraticShortCharacterSum F E χ a t =
      ∑' d : monicDivisors (quadraticInactiveModulus hE hs χ), moebius d.val *
        ∑' s : {s : degreeLT F t // d.val ∣ a+s.val},
          quotientJacobi (quadraticActiveConductor_monic hE hs χ)
            (Ideal.Quotient.mk _ (a+s.val.val)) :=
  quadraticShortCharacterSum_eq_moebius_sum_of_factorization
    (quadraticInactiveModulus_monic hE hs χ) χ _
    (quadratic_conductor_factorization hF hE hs hχ) a t
end
end ChowlaAndTwinPrimeOverFqT
