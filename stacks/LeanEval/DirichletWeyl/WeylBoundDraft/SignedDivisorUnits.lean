module
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SignedDivisorUnits

/-- Coprimality of the absolute frequency is the actual unit condition, including negative n. -/
lemma unit_iff {q : ℕ} {n : ℤ} : IsUnit (n : ZMod q) ↔ n.natAbs.Coprime q := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime,Int.isCoprime_iff_gcd_eq_one,
    Int.gcd_def,Int.natAbs_natCast,Nat.gcd_comm,Nat.coprime_iff_gcd_eq_one]

/-- A signed divisor and its exact integral quotient are both units at an unramified frequency. -/
lemma divisor_quotient {q : ℕ} {n d : ℤ} (hn : IsUnit (n : ZMod q)) (hd : d∣n) :
    IsUnit (d : ZMod q)∧IsUnit (n/d : ZMod q) := by
  have he : (d : ZMod q)*(n/d : ZMod q)=(n : ZMod q) := by
    rw [←Int.cast_mul,Int.mul_ediv_cancel' hd]
  rw [←he] at hn
  exact IsUnit.mul_iff.mp hn

lemma factors {a b : ℕ} {n : ℤ} (hn : n.natAbs.Coprime (a*b)) :
    IsUnit (n : ZMod a)∧IsUnit (n : ZMod b) := by
  exact ⟨unit_iff.mpr (Nat.Coprime.of_dvd_right (dvd_mul_right a b) hn),
    unit_iff.mpr (Nat.Coprime.of_dvd_right (dvd_mul_left b a) hn)⟩

/-- Divisors and quotients of an odd signed integer are odd. -/
lemma odd_divisor_quotient {n d : ℤ} (hn : ¬(2:ℤ)∣n) (hd : d∣n) :
    (¬(2:ℤ)∣d)∧(¬(2:ℤ)∣n/d) := by
  constructor
  · exact fun h=>hn (h.trans hd)
  · intro h
    apply hn
    rw [←Int.mul_ediv_cancel' hd]
    exact dvd_mul_of_dvd_right h d

end DirichletWeylBound.SignedDivisorUnits
