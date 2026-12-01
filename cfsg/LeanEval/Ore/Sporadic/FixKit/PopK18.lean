module

public import LeanEval.Ore.Sporadic.FixKit.Fix
public import CFSG.Certificates.Kernel.LceSP.Popcount
public import CFSG.Certificates.Kernel.LceSP.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

public section

namespace FixKit

open CFSG.KC CFSG.Certificates.LceP Finset

theorem popcount_18 (x : ℕ) : popcount x 262144 = ∑ j ∈ range 262144, x / 2 ^ j % 2 := by
  set x1 := swarStep 262144 1 x
  set x2 := swarStep 262144 2 x1
  set x3 := swarStep 262144 4 x2
  set x4 := swarStep 262144 8 x3
  have c1 : ds 2 x1 131072 = ds 1 x 262144 :=
    ds_swarStep (b := 1) (b2 := 2) (m := 131072) (m2 := 262144) (n := 262144) (by norm_num) rfl
      rfl rfl x
  have c2 : ds 4 x2 65536 = ds 2 x1 131072 :=
    ds_swarStep (b := 2) (b2 := 4) (m := 65536) (m2 := 131072) (n := 262144) (by norm_num) rfl
      rfl rfl x1
  have c3 : ds 8 x3 32768 = ds 4 x2 65536 :=
    ds_swarStep (b := 4) (b2 := 8) (m := 32768) (m2 := 65536) (n := 262144) (by norm_num) rfl
      rfl rfl x2
  have c4 : ds 16 x4 16384 = ds 8 x3 32768 :=
    ds_swarStep (b := 8) (b2 := 16) (m := 16384) (m2 := 32768) (n := 262144) (by norm_num) rfl
      rfl rfl x3
  have hrep := swarStep_rep (b := 16) (b2 := 32) (m := 8192) (n := 262144) (by norm_num) rfl rfl x4
  set e : ℕ → ℕ := fun t => x4 / 2 ^ (16 * (2 * t)) % 2 ^ 16 + x4 / 2 ^ (16 * (2 * t + 1)) % 2 ^ 16
  have hT : ∑ t ∈ range (8191 + 1), e t = ds 1 x 262144 := by
    rw [← c1, ← c2, ← c3, ← c4]
    unfold ds
    exact sum_pairs (fun j => x4 / 2 ^ (16 * j) % 2 ^ 16) 8192
  have hTle : ∑ t ∈ range (8191 + 1), e t ≤ 262144 := by
    rw [hT]
    exact ds_one_le x 262144
  obtain ⟨Lw, Hh, hm, hL⟩ := mul_gs (2 ^ 32) 8191 e
  have h3 : (2 : ℕ) ^ 32 = 4294967295 + 1 := by norm_num
  have hG : Nat.div (Nat.sub (Nat.shiftLeft 1 262144) 1) 4294967295 = gs (2 ^ 32) 8192 := by
    rw [h3]
    exact gs_shl 4294967295 8192 262144 (by norm_num) (by rw [← h3, ← pow_mul])
  generalize hX : (2 : ℕ) ^ 32 = X at hm hL hG
  have hX1 : X = 4294967295 + 1 := by rw [← hX, h3]
  have hLw : Lw < X ^ 8191 := by
    have h1 := gs_mul 4294967295 8191
    rw [← hX1] at h1
    have h2 : Lw ≤ 4294967295 * gs X 8191 :=
      le_trans hL (Nat.mul_le_mul_right _ (by omega))
    omega
  change Nat.land (Nat.shiftRight (Nat.mul (swarStep 262144 16 x4)
    (Nat.div (Nat.sub (Nat.shiftLeft 1 262144) 1) 4294967295)) (Nat.sub 262144 32)) 4294967295 = _
  rw [hG]
  change (swarStep 262144 16 x4 * gs X 8192) >>> (32 * 8191) &&& (2 ^ 32 - 1) = _
  rw [hrep, Nat.and_two_pow_sub_one_eq_mod, shr32, hX]
  change (∑ t ∈ range (8191 + 1), e t * X ^ t) * gs X (8191 + 1) / X ^ 8191 % X = _
  rw [hm]
  have e2 : Lw + X ^ 8191 * (∑ t ∈ range (8191 + 1), e t) + X ^ (8191 + 1) * Hh =
      Lw + X ^ 8191 * ((∑ t ∈ range (8191 + 1), e t) + X * Hh) := by ring
  have hX0 : 0 < X := by
    rw [hX1]
    exact Nat.succ_pos _
  have hpos : 0 < X ^ 8191 := pow_pos hX0 _
  rw [e2, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hLw, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), hT, ds_one]


theorem popOK_K18 : PopOK 18 := fun x => by
  rw [show (2 : Nat) ^ 18 = 262144 by norm_num]
  exact popcount_18 x

end FixKit
