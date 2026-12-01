module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Finite monic divisor carriers and their complementary-divisor involution. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- The normalized divisor carrier of a polynomial. -/
def monicDivisors (f : F[X]) : Set F[X] := {a | a.Monic ∧ a ∣ f}

/-- Over a finite field, a nonzero polynomial has finitely many monic divisors. -/
theorem finite_monicDivisors [Finite F] {f : F[X]} (hf : f ≠ 0) :
    (monicDivisors f).Finite := by
  let : Finite (Polynomial.degreeLT F (f.natDegree + 1)) :=
    Finite.of_equiv (Fin (f.natDegree + 1) → F)
      (Polynomial.degreeLTEquiv F (f.natDegree + 1)).toEquiv.symm
  apply (Set.toFinite (Polynomial.degreeLT F (f.natDegree + 1) : Set F[X])).subset
  intro a ha
  exact Polynomial.mem_degreeLT.mpr
    ((Polynomial.natDegree_lt_iff_degree_lt ha.1.ne_zero).mp
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd ha.2 hf)))

/-- The standard exact quotient is the complementary monic divisor. -/
noncomputable def monicDivisorComplement {f : F[X]} (hf : f.Monic)
    (a : monicDivisors f) : monicDivisors f :=
  ⟨f / (a : F[X]),
    a.prop.1.of_mul_monic_left (by
      rwa [EuclideanDomain.mul_div_cancel' a.prop.1.ne_zero a.prop.2]),
    EuclideanDomain.div_dvd_of_dvd a.prop.2⟩

@[simp]
theorem monicDivisorComplement_coe {f : F[X]} (hf : f.Monic) (a : monicDivisors f) :
    (monicDivisorComplement hf a : F[X]) = f / (a : F[X]) := rfl

/-- A divisor times its complement is the original polynomial. -/
theorem mul_monicDivisorComplement {f : F[X]} (hf : f.Monic) (a : monicDivisors f) :
    (a : F[X]) * (monicDivisorComplement hf a : F[X]) = f :=
  EuclideanDomain.mul_div_cancel' a.prop.1.ne_zero a.prop.2

/-- Complementation is involutive on monic divisors of a monic polynomial. -/
theorem monicDivisorComplement_involutive {f : F[X]} (hf : f.Monic) :
    Function.Involutive (monicDivisorComplement hf) := by
  intro a
  apply Subtype.ext
  apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _
    (monicDivisorComplement hf a).prop.1.ne_zero
    (monicDivisorComplement hf a).prop.2).mpr
  simpa only [mul_comm] using (mul_monicDivisorComplement hf a).symm

/-- Complementation is a canonical equivalence of the monic divisor carrier. -/
noncomputable def monicDivisorComplementEquiv {f : F[X]} (hf : f.Monic) :
    monicDivisors f ≃ monicDivisors f where
  toFun := monicDivisorComplement hf
  invFun := monicDivisorComplement hf
  left_inv := monicDivisorComplement_involutive hf
  right_inv := monicDivisorComplement_involutive hf

/-- Divisor and complementary-divisor degrees add to the degree of `f`. -/
theorem natDegree_add_monicDivisorComplement {f : F[X]} (hf : f.Monic)
    (a : monicDivisors f) :
    (a : F[X]).natDegree + (monicDivisorComplement hf a : F[X]).natDegree =
      f.natDegree := by
  calc
    (a : F[X]).natDegree + (monicDivisorComplement hf a : F[X]).natDegree =
        ((a : F[X]) * (monicDivisorComplement hf a : F[X])).natDegree :=
      (Polynomial.natDegree_mul a.prop.1.ne_zero
        (monicDivisorComplement hf a).prop.1.ne_zero).symm
    _ = f.natDegree := congrArg Polynomial.natDegree (mul_monicDivisorComplement hf a)

end ChowlaAndTwinPrimeOverFqT
