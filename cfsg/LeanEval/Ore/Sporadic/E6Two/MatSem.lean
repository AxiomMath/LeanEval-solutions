module

public import LeanEval.Ore.Sporadic.E6Two.MatCode
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Semantics of the packed `F₄` matrix codes
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

section Bits

theorem testBit_ofRows : ∀ (rs : List ℕ), (∀ r ∈ rs, r < 2 ^ 27) → ∀ a b : ℕ, b < 27 →
    (ofRows rs).testBit (27 * a + b) = (rs.getD a 0).testBit b := by
  intro rs
  induction rs with
  | nil => intro _ a b _; simp [ofRows]
  | cons r rs ih =>
    intro h a b hb
    have hr : r < 2 ^ 27 := h r (by simp)
    have hrs : ∀ s ∈ rs, s < 2 ^ 27 := fun s hs => h s (by simp [hs])
    have e : ofRows (r :: rs) = r ||| (ofRows rs <<< 27) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases a with
    | zero =>
      have : ¬ (27 ≤ b) := by omega
      simp [this]
    | succ a =>
      have h1 : r.testBit (27 * (a + 1) + b) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : 27 * (a + 1) + b - 27 = 27 * a + b := by omega
      have h3 : 27 ≤ 27 * (a + 1) + b := by omega
      simp only [h1, h2, h3, decide_true, Bool.true_and, Bool.false_or, ih hrs a b hb,
        List.getD_cons_succ]

theorem testBit_rowOf (B j b : ℕ) (hb : b < 27) : (rowOf B j).testBit b = B.testBit (27 * j + b) := by
  unfold rowOf
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp [hb, add_comm]

theorem rowOf_lt (B j : ℕ) : rowOf B j < 2 ^ 27 := by
  unfold rowOf
  exact lt_of_le_of_lt Nat.and_le_right (by omega)

theorem crow_lt (A B i : ℕ) : crow A B i < 2 ^ 27 := by
  unfold crow
  have : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ 27 →
      l.foldl (fun acc j => if A.testBit (27 * i + j) then acc ^^^ rowOf B j else acc) acc
        < 2 ^ 27 := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons j l ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact Nat.xor_lt_two_pow h (rowOf_lt B j)
      · exact h
  exact this _ 0 (by positivity)

theorem testBit_crow (A B i b : ℕ) (hb : b < 27) :
    (crow A B i).testBit b = (List.range 27).foldl
      (fun acc j => xor acc (A.testBit (27 * i + j) && B.testBit (27 * j + b))) false := by
  unfold crow
  have : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun acc j => if A.testBit (27 * i + j) then acc ^^^ rowOf B j else acc) acc).testBit b
        = l.foldl (fun acc j => xor acc (A.testBit (27 * i + j) && B.testBit (27 * j + b)))
            (acc.testBit b) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons j l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      by_cases hA : A.testBit (27 * i + j) = true
      · simp [hA, Nat.testBit_xor, testBit_rowOf B j b hb]
      · have hA' : A.testBit (27 * i + j) = false := by simpa using hA
        simp [hA']
  rw [this]
  simp

theorem testBit_mul2 (A B a b : ℕ) (ha : a < 27) (hb : b < 27) :
    (mul2 A B).testBit (27 * a + b) = (List.range 27).foldl
      (fun acc j => xor acc (A.testBit (27 * a + j) && B.testBit (27 * j + b))) false := by
  unfold mul2
  rw [testBit_ofRows _ (by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    exact crow_lt A B i) a b hb]
  have : ((List.range 27).map (crow A B)).getD a 0 = crow A B a := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, ha]
  rw [this, testBit_crow A B a b hb]

end Bits

section Sem

variable {k : Type*} [Field k]

/-- `0/1` of a bit. -/
@[expose] def bk (b : Bool) : k := if b then 1 else 0

variable (h2 : (2 : k) = 0)
include h2

theorem bk_xor (x y : Bool) : (bk (xor x y) : k) = bk x + bk y := by
  have : (1 : k) + 1 = 0 := by rw [← two_mul, ← h2]; simp [h2]
  cases x <;> cases y <;> simp [bk, this]

theorem bk_and (x y : Bool) : (bk (x && y) : k) = bk x * bk y := by
  cases x <;> cases y <;> simp [bk]

theorem bk_foldl (f : ℕ → Bool) (n : ℕ) :
    (bk ((List.range n).foldl (fun acc j => xor acc (f j)) false) : k) =
      ∑ j ∈ Finset.range n, bk (f j) := by
  induction n with
  | zero => simp [bk]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, bk_xor h2, ih,
      Finset.sum_range_succ]

/-- The value of entry `(a, b)` of a code. -/
@[expose] def val (ω : k) (A : ℕ × ℕ) (a b : ℕ) : k :=
  bk (A.1.testBit (27 * a + b)) + bk (A.2.testBit (27 * a + b)) * ω

theorem val_mulC (ω : k) (hω : ω * ω = ω + 1) (A B : ℕ × ℕ) (a b : ℕ) (ha : a < 27) (hb : b < 27) :
    val ω (mulC A B) a b = ∑ c ∈ Finset.range 27, val ω A a c * val ω B c b := by
  have key : ∀ (P Q : ℕ), (bk ((mul2 P Q).testBit (27 * a + b)) : k) =
      ∑ c ∈ Finset.range 27, bk (P.testBit (27 * a + c)) * bk (Q.testBit (27 * c + b)) := by
    intro P Q
    rw [testBit_mul2 P Q a b ha hb, bk_foldl h2]
    exact Finset.sum_congr rfl fun c _ => bk_and h2 _ _
  have e : ∀ c, val ω A a c * val ω B c b =
      (bk (A.1.testBit (27 * a + c)) * bk (B.1.testBit (27 * c + b)) +
        bk (A.2.testBit (27 * a + c)) * bk (B.2.testBit (27 * c + b))) +
      (bk (A.1.testBit (27 * a + c)) * bk (B.2.testBit (27 * c + b)) +
        bk (A.2.testBit (27 * a + c)) * bk (B.1.testBit (27 * c + b)) +
        bk (A.2.testBit (27 * a + c)) * bk (B.2.testBit (27 * c + b))) * ω := by
    intro c
    unfold val
    linear_combination (bk (A.2.testBit (27 * a + c)) * bk (B.2.testBit (27 * c + b))) * hω
  rw [Finset.sum_congr rfl fun c _ => e c]
  unfold val mulC
  simp only [Nat.testBit_xor, bk_xor h2, key, Finset.sum_add_distrib, ← Finset.sum_mul]

end Sem

end CFSG.LeanEval.Ore.E6Two
