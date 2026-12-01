module

public import LeanEval.Ore.Sporadic.HN5b.Inj
public import LeanEval.Ore.Sporadic.HN5b.Reach
import Mathlib.Tactic.IntervalCases

/-! From the kernel checks to statements about the key values (no group theory yet). -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.MonsterConv.Perm

/-- the value of lane `r` of a three-plane coordinate -/
@[expose] def xv (L X r : Nat) : Nat :=
  (X.testBit r).toNat + 2 * (X.testBit (1 * L + r)).toNat + 4 * (X.testBit (2 * L + r)).toNat

theorem bits_aux : ∀ (b0 b1 b2 : Bool), ¬ (b2 = true ∧ (b0 = true ∨ b1 = true)) →
    b0.toNat + 2 * b1.toNat + 4 * b2.toNat < 5 := by decide

theorem digit_aux : ∀ (b0 b1 b2 : Bool), (b : Nat) → b < 3 →
    (decide ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat) / 2 ^ b % 2 = 1)) =
      (if b = 0 then b0 else if b = 1 then b1 else b2) := by
  intro b0 b1 b2 b hb
  interval_cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem pln_testBit {L X b r : Nat} (hr : r < L) : (pln L X b).testBit r = X.testBit (b * L + r) := by
  rw [bits_pln L X b r]; simp [hr]

theorem valid_sound {L X : Nat} (h : validOK L X = true) : V5 L (xv L X) := by
  intro r hr
  unfold validOK at h
  have e := Nat.eq_of_beq_eq_true h
  have h2 : (Nat.land (pln L X 2) (Nat.lor (pln L X 0) (pln L X 1))).testBit r = false := by
    rw [e]; exact Nat.zero_testBit r
  have hl : ∀ a b : Nat, Nat.land a b = a &&& b := fun _ _ => rfl
  have hl' : ∀ a b : Nat, Nat.lor a b = a ||| b := fun _ _ => rfl
  simp only [hl, hl', Nat.testBit_and, Nat.testBit_or] at h2
  rw [pln_testBit hr, pln_testBit hr, pln_testBit hr] at h2
  unfold xv
  apply bits_aux
  intro ⟨a, b⟩
  simp only [Nat.zero_mul, Nat.zero_add] at h2
  rcases b with b | b <;> simp_all

theorem bin3_sound {L X : Nat} : Bin3 L X (xv L X) := by
  intro b hb q
  rw [bits_pln L X b q]
  by_cases hq : q < L
  · simp only [hq, decide_true, Bool.true_and]
    unfold xv
    rw [digit_aux _ _ _ b hb]
    interval_cases b <;> simp
  · simp [hq]

theorem toNat_testBit (x i : Nat) : (x.testBit i).toNat = (x >>> i) % 2 := by
  rw [Nat.testBit]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with h | h
  · simp [Nat.and_one_is_mod, h]
  · simp [Nat.and_one_is_mod, h]

theorem val0_eq (L X : Nat) : val0 L X = xv L X 0 := by
  unfold val0 xv
  simp only [Nat.add_zero, Nat.mul_zero, toNat_testBit, Nat.one_mul, Nat.shiftRight_zero]
  rfl


theorem ystack_succ (L : Nat) (X : Nat → Nat) (m : Nat) :
    ystack L X (m + 1) = Nat.lor (ystack L X m) (Nat.shiftLeft (pln L (X (m / 3)) (2 - m % 3)) (m * L)) := rfl

theorem ystack_high (L : Nat) (X : Nat → Nat) (m : Nat) :
    ∀ q, m * L ≤ q → (ystack L X m).testBit q = false := by
  induction m with
  | zero => intro q _; exact Nat.zero_testBit q
  | succ m ih =>
    intro q hq
    have hm : (m + 1) * L = m * L + L := by rw [Nat.add_mul, Nat.one_mul]
    rw [ystack_succ]
    show ((ystack L X m) ||| ((pln L (X (m / 3)) (2 - m % 3)) <<< (m * L))).testBit q = false
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih q (by omega)]
    have : ¬ (q - m * L < L) := by omega
    rw [bits_pln]
    simp [this]

theorem ystack_bit (L : Nat) (X : Nat → Nat) (m : Nat) :
    ∀ i, i < m → ∀ r, r < L → (ystack L X m).testBit (i * L + r) = (pln L (X (i / 3)) (2 - i % 3)).testBit r := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi r hr
    rw [ystack_succ]
    show ((ystack L X m) ||| ((pln L (X (m / 3)) (2 - m % 3)) <<< (m * L))).testBit (i * L + r) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
    · rw [ih i him r hr]
      have : ¬ (m * L ≤ i * L + r) := by
        have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt him)
        rw [Nat.succ_mul] at this; omega
      simp [this]
    · rw [ystack_high L X i (i * L + r) (by omega), show i * L + r - i * L = r by omega]
      simp

end Om
