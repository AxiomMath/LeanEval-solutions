module

import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.ZMod.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.BoundaryTwoAdic

/-- The original modulus-four unit condition is exactly oddness, also for negative integers. -/
theorem unit_iff (c : ℤ) : IsUnit (c : ZMod 4) ↔ ¬(2 : ℤ) ∣ c := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  norm_num only [Nat.cast_ofNat]
  rw [show (4 : ℤ) = 2*2 by norm_num, IsCoprime.mul_left_iff]
  rw [Int.isCoprime_two_left]
  simp only [and_self, ← Int.not_even_iff_odd, even_iff_two_dvd]

/-- The middle residue is exactly twice an odd signed integer. -/
theorem middle_iff (d : ℤ) : (2*d : ZMod 4) = 2 ↔ ¬(2 : ℤ) ∣ d := by
  rw [show (2*(d : ZMod 4)) = ((2*d : ℤ) : ZMod 4) by push_cast; rfl,
    ZMod.intCast_eq_iff]
  norm_num only [show (2 : ZMod 4).val = 2 by decide +kernel, Nat.cast_ofNat]
  rw [Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k,hk⟩
    omega
  · intro hd
    refine ⟨d/2,?_⟩
    omega

/-- A middle residue is an even integer. -/
theorem two_dvd_of_middle {c : ℤ} (hc : (c : ZMod 4) = 2) : (2 : ℤ) ∣ c := by
  rw [ZMod.intCast_eq_iff] at hc
  norm_num only [show (2 : ZMod 4).val = 2 by decide +kernel, Nat.cast_ofNat] at hc
  obtain ⟨k,hk⟩ := hc
  exact ⟨1+2*k, by omega⟩

/-- Odd signed divisors of twice n already divide n. -/
theorem odd_dvd_cancel {d n : ℤ} (hd : ¬(2 : ℤ) ∣ d) (h : d ∣ n*2) : d ∣ n := by
  have hc : IsCoprime d 2 := Int.isCoprime_two_right.mpr (Int.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hd))
  exact hc.dvd_of_dvd_mul_right h
/-- Exact even but not four-divisible description of the middle residue. -/
theorem middle_int_iff (c : ℤ) :
    (c : ZMod 4) = 2 ↔ (2 : ℤ) ∣ c ∧ ¬(4 : ℤ) ∣ c := by
  rw [ZMod.intCast_eq_iff]
  norm_num only [show (2 : ZMod 4).val = 2 by decide +kernel, Nat.cast_ofNat]
  simp only [Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k,hk⟩
    omega
  · intro hc
    refine ⟨c/4,?_⟩
    omega
end DirichletWeylBound.BoundaryTwoAdic
