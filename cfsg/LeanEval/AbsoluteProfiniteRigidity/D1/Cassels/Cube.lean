module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Hensel
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Cassels helper: a primitive cube root of unity in `ℤ_[p]` forces `p ≡ 1 (mod 3)`.

Main result `mod_three_of_cube_root`; used to guarantee `p ≡ 1 (mod 3)` in the Cassels embedding theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- If `p > 3` and `ℤ_[p]` contains a root of `z² + z + 1`, then `p ≡ 1 (mod 3)`. -/
theorem mod_three_of_cube_root (p : ℕ) [Fact p.Prime] (hp : 3 < p) (z : ℤ_[p])
    (hz : z ^ 2 + z + 1 = 0) : p % 3 = 1 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  set a : ZMod p := PadicInt.toZMod z with ha
  have h2 : a ^ 2 + a + 1 = 0 := by
    have := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hz
    simpa [ha] using this
  have h3 : a ^ 3 = 1 := by
    have : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by ring
    rw [h2, mul_zero] at this
    exact sub_eq_zero.1 this
  have hne1 : a ≠ 1 := by
    intro h
    rw [h] at h2
    have : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h2
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hord : orderOf a = 3 := orderOf_eq_prime h3 hne1
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at h3; simp at h3
  have hdvd : orderOf a ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha0
  rw [hord] at hdvd
  omega

end AbsoluteProfiniteRigidity.Submission.D1
