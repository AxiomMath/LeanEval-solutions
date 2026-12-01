module

public import LeanEval.Ore.Sporadic.Co1.Rows

/-!
# Byte-table application of a packed matrix

`ap3 (tabB M 0) (tabB M 1) (tabB M 2) v = vmF 24 M v` for `v < 2^24`: three lookups into packed
256-entry tables instead of a 24-step loop (about ten times fewer kernel operations).
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.M1F2

/-- Field `t` (24 bits) of a packed table. -/
@[expose] def fldT (T t : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 24 t)) 16777215

@[expose] def ap3 (T0 T1 T2 v : Nat) : Nat :=
  Nat.xor (Nat.xor (fldT T0 (Nat.land v 255)) (fldT T1 (Nat.land (Nat.shiftRight v 8) 255)))
    (fldT T2 (Nat.shiftRight v 16))

theorem xor_step (ta tb : Bool) (r A B : Nat) :
    (if (ta ^^ tb) = true then r ^^^ (A ^^^ B) else A ^^^ B) =
      (if ta = true then r ^^^ A else A) ^^^ (if tb = true then r ^^^ B else B) := by
  cases ta <;> cases tb <;> simp [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm]

theorem vsum_xor (w M a b : Nat) : ∀ n,
    Nat.rec (motive := fun _ => Nat) 0
      (fun k acc => if (a ^^^ b).testBit k = true then rowF w M k ^^^ acc else acc) n =
    Nat.rec (motive := fun _ => Nat) 0
      (fun k acc => if a.testBit k = true then rowF w M k ^^^ acc else acc) n ^^^
    Nat.rec (motive := fun _ => Nat) 0
      (fun k acc => if b.testBit k = true then rowF w M k ^^^ acc else acc) n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.rec_add_one]
    rw [ih, Nat.testBit_xor]
    exact xor_step _ _ _ _ _

theorem vmF_xor (d M a b : Nat) : vmF d M (a ^^^ b) = vmF d M a ^^^ vmF d M b := by
  rw [CFSG.KC.F2W.vmF_rec, CFSG.KC.F2W.vmF_rec, CFSG.KC.F2W.vmF_rec]
  exact vsum_xor d M a b d

theorem fldT_testBit (T t j : Nat) :
    (fldT T t).testBit j = (decide (j < 24) && T.testBit (24 * t + j)) := by
  have h : (16777215 : Nat) = 2 ^ 24 - 1 := by norm_num
  unfold fldT
  change ((T >>> (24 * t)) &&& 16777215).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h, Nat.testBit_two_pow_sub_one]
  cases hj : decide (j < 24) <;> simp [Nat.add_comm]

/-- The partial table with `n` entries. -/
@[expose] noncomputable def tabN (M b n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc ||| 
    (vmF 24 M (t <<< (8 * b))) <<< (24 * t)) n

/-- Packed table of `vmF 24 M (t <<< (8*b))` for `t < 256`. -/
@[expose] noncomputable def tabB (M b : Nat) : Nat := tabN M b 256

theorem tabN_lt (M b : Nat) : ∀ n, tabN M b n < 2 ^ (24 * n) := by
  intro n
  induction n with
  | zero => simp [tabN]
  | succ n ih =>
    have h1 : tabN M b (n + 1) = tabN M b n ||| (vmF 24 M (n <<< (8 * b))) <<< (24 * n) := rfl
    rw [h1]
    refine Nat.or_lt_two_pow (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    rw [Nat.shiftLeft_eq, show 24 * (n + 1) = 24 + 24 * n by ring, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (CFSG.KC.F2W.vmF_lt 24 M _) (Nat.two_pow_pos _) |>.trans_le
      (by rw [Nat.mul_comm])

theorem tabN_fld (M b : Nat) : ∀ n t, t < n →
    fldT (tabN M b n) t = vmF 24 M (t <<< (8 * b)) := by
  intro n
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    have h1 : tabN M b (n + 1) = tabN M b n ||| (vmF 24 M (n <<< (8 * b))) <<< (24 * n) := rfl
    apply Nat.eq_of_testBit_eq
    intro j
    rw [fldT_testBit, h1, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < 24
    · simp only [hj, decide_true, Bool.true_and]
      rcases Nat.lt_or_ge t n with htn | htn
      · rw [← ih t htn, fldT_testBit]
        have : ¬ 24 * n ≤ 24 * t + j := by omega
        simp [hj, this]
      · have htn' : t = n := by omega
        subst htn'
        have h0 : (tabN M b t).testBit (24 * t + j) = false := by
          apply Nat.testBit_lt_two_pow
          exact lt_of_lt_of_le (tabN_lt M b t) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have : 24 * t ≤ 24 * t + j := by omega
        simp [h0, this]
    · have hb : (vmF 24 M (t <<< (8 * b))).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (CFSG.KC.F2W.vmF_lt 24 M _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hj, hb]

theorem decomp24 (v : Nat) (hv : v < 2 ^ 24) :
    v = ((v &&& 255) ^^^ (((v >>> 8) &&& 255) <<< 8)) ^^^ ((v >>> 16) <<< 16) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : j < 8
  · have : ¬ 8 ≤ j := by omega
    have : ¬ 16 ≤ j := by omega
    have : (255 : Nat).testBit j = true := by
      rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simpa using h1
    simp [*]
  · by_cases h2 : j < 16
    · have h255 : (255 : Nat).testBit (j - 8) = true := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      have : (255 : Nat).testBit j = false := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      have : ¬ 16 ≤ j := by omega
      simp [*, show 8 + (j - 8) = j by omega]
      intro _; omega
    · by_cases h3 : j < 24
      · have : (255 : Nat).testBit j = false := by
          rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
        have h255 : (255 : Nat).testBit (j - 8) = false := by
          rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
        simp [*, show 16 + (j - 16) = j by omega]
        intro _; omega
      · have hj : v.testBit j = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have : (255 : Nat).testBit j = false := by
          rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
        have h255 : (255 : Nat).testBit (j - 8) = false := by
          rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
        have h5 : v.testBit (j - 16 + 16) = false := by
          rw [show j - 16 + 16 = j by omega]; exact hj
        simp [*, show 8 + (j - 8) = j by omega]
        intro _
        rw [show 16 + (j - 16) = j by omega]; exact hj

theorem ap3_eq (M v : Nat) (hv : v < 2 ^ 24) :
    ap3 (tabB M 0) (tabB M 1) (tabB M 2) v = vmF 24 M v := by
  have e0 := tabN_fld M 0 256 (v &&& 255) (by
    have : v &&& 255 < 256 := Nat.and_lt_two_pow v (by norm_num : 255 < 2 ^ 8)
    omega)
  have e1 := tabN_fld M 1 256 ((v >>> 8) &&& 255) (by
    have : (v >>> 8) &&& 255 < 256 := Nat.and_lt_two_pow _ (by norm_num : 255 < 2 ^ 8)
    omega)
  have e2 := tabN_fld M 2 256 (v >>> 16) (by
    rw [Nat.shiftRight_eq_div_pow]
    omega)
  unfold ap3 tabB
  change fldT (tabN M 0 256) (v &&& 255) ^^^ fldT (tabN M 1 256) ((v >>> 8) &&& 255) ^^^
    fldT (tabN M 2 256) (v >>> 16) = _
  rw [e0, e1, e2, ← vmF_xor, ← vmF_xor]
  congr 1
  simp only [Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one, Nat.mul_two]
  have := decomp24 v hv
  conv_rhs => rw [this]

end CFSG.LeanEval.Ore.Co1S
