module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! A simple pole cannot disappear under formal differentiation. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- The numerator of the derivative of `W/(V*P)` is nonzero at a separable
irreducible factor `P` which divides neither `W` nor `V`. -/
theorem simple_pole_derivative_ne_zero_of_separable {P W V : F[X]}
    (hP : Irreducible P) (hsep : P.Separable) (hW : ¬P ∣ W) (hV : ¬P ∣ V) :
    Polynomial.derivative W * (V * P) - W * Polynomial.derivative (V * P) ≠ 0 := by
  intro hz
  have hprime : Prime P := hP.prime
  have hleft : P ∣ Polynomial.derivative W * (V * P) :=
    dvd_mul_of_dvd_right (dvd_mul_left P V) _
  have hright : P ∣ W * Polynomial.derivative (V * P) :=
    (sub_eq_zero.mp hz) ▸ hleft
  have hd : P ∣ Polynomial.derivative (V * P) :=
    (hprime.dvd_mul.mp hright).resolve_left hW
  rw [Polynomial.derivative_mul] at hd
  have hfirst : P ∣ Polynomial.derivative V * P := dvd_mul_left P _
  have htail : P ∣ V * Polynomial.derivative P := by
    simpa only [add_sub_cancel_left] using dvd_sub hd hfirst
  have hdP : P ∣ Polynomial.derivative P := (hprime.dvd_mul.mp htail).resolve_left hV
  exact hP.not_isUnit ((Polynomial.separable_def P).mp hsep |>.isUnit_of_dvd hdP)

/-- In particular, the simple-pole derivative numerator is nonzero over a perfect
field; finite fields satisfy this hypothesis automatically. -/
theorem simple_pole_derivative_ne_zero [PerfectField F] {P W V : F[X]}
    (hP : Irreducible P) (hW : ¬P ∣ W) (hV : ¬P ∣ V) :
    Polynomial.derivative W * (V * P) - W * Polynomial.derivative (V * P) ≠ 0 :=
  simple_pole_derivative_ne_zero_of_separable hP
    (PerfectField.separable_of_irreducible hP) hW hV

end ChowlaAndTwinPrimeOverFqT
