module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Polynomial.Div

/-!
# Bitmask model of `(ZMod 2)[X]`

`toPoly m` is the polynomial whose coefficient of `X^i` is the bit `i` of `m`; `pmul` is
carry-less multiplication.  Used to make the polynomials of the rational canonical form decidable.
-/

public section
noncomputable section
open Polynomial

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover

/-- Polynomial with coefficient bits `m`. -/
@[expose] def toPoly (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range m, if m.testBit i then X ^ i else 0

/-- Carry-less product with fuel. -/
@[expose] def pmulF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ pmulF k (a * 2) (b / 2)

@[expose] def pmul (a b : ℕ) : ℕ := pmulF 64 a b

@[expose] def ppow (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => pmul (ppow m e) m

lemma coeff_toPoly (m j : ℕ) : (toPoly m).coeff j = if m.testBit j then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finset_sum_coeff]
  by_cases hj : j < m
  · have : ∀ i ∈ Finset.range m, (if m.testBit i then (X : (ZMod 2)[X]) ^ i else 0).coeff j =
        if i = j then (if m.testBit j then 1 else 0) else 0 := by
      intro i _
      by_cases hij : i = j
      · subst hij; by_cases h : m.testBit i <;> simp [h]
      · by_cases h : m.testBit i <;> simp [h, coeff_X_pow, Ne.symm hij, hij]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range m) j]
    simp [hj]
  · have h0 : m.testBit j = false := by
      apply Nat.testBit_eq_false_of_lt
      calc m < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h0]
    apply Finset.sum_eq_zero
    intro i hi
    have : i ≠ j := by have := Finset.mem_range.mp hi; omega
    by_cases h : m.testBit i <;> simp [h, coeff_X_pow, this.symm]

lemma toPoly_ext {p : (ZMod 2)[X]} {m : ℕ} (h : ∀ j, p.coeff j = if m.testBit j then 1 else 0) :
    p = toPoly m := by
  ext j; rw [h, coeff_toPoly]


lemma toPoly_split (m : ℕ) :
    toPoly m = (if m % 2 = 1 then 1 else 0) + X * toPoly (m / 2) := by
  ext j
  rw [coeff_toPoly]
  rcases j with _ | j
  · by_cases h : m % 2 = 1
    · simp [h, Nat.testBit_zero, coeff_X_mul_zero]
    · have : m % 2 = 0 := by omega
      simp [this, Nat.testBit_zero, coeff_X_mul_zero]
  · rw [coeff_add, coeff_X_mul, coeff_toPoly, Nat.testBit_succ]
    by_cases h : m % 2 = 1 <;> simp [h, coeff_one]

lemma toPoly_xor (a b : ℕ) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext j
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, Nat.testBit_xor]
  by_cases h1 : a.testBit j <;> by_cases h2 : b.testBit j <;> simp [h1, h2] <;> decide

lemma toPoly_mul_two (a : ℕ) : toPoly (a * 2) = X * toPoly a := by
  rw [toPoly_split]
  simp

lemma toPoly_zero : toPoly 0 = 0 := by simp [toPoly]

lemma toPoly_one : toPoly 1 = 1 := by
  rw [toPoly_split]; simp [toPoly_zero]

lemma toPoly_pmulF (k : ℕ) : ∀ a b : ℕ, b < 2 ^ k → toPoly (pmulF k a b) = toPoly a * toPoly b := by
  induction k with
  | zero =>
    intro a b hb
    have : b = 0 := by simpa using hb
    subst this; simp [pmulF, toPoly_zero]
  | succ k ih =>
    intro a b hb
    rw [pmulF, toPoly_xor, ih (a * 2) (b / 2) (by rw [pow_succ] at hb; omega), toPoly_mul_two,
      toPoly_split b]
    by_cases h : b % 2 = 1
    · simp [h]; ring
    · simp [h, toPoly_zero]; ring

lemma toPoly_pmul (a b : ℕ) (hb : b < 2 ^ 64) : toPoly (pmul a b) = toPoly a * toPoly b :=
  toPoly_pmulF 64 a b hb


lemma toPoly_ppow (m : ℕ) (hm : m < 2 ^ 64) (e : ℕ) : toPoly (ppow m e) = toPoly m ^ e := by
  induction e with
  | zero => simp [ppow, toPoly_one]
  | succ e ih => rw [ppow, toPoly_pmul _ _ hm, ih, pow_succ]

lemma natDegree_toPoly {M : ℕ} (hM : M ≠ 0) : (toPoly M).natDegree = M.log2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_toPoly]
    have : M.testBit j = false := by
      apply Nat.testBit_eq_false_of_lt
      have := Nat.lt_log2_self (n := M)
      calc M < 2 ^ (M.log2 + 1) := Nat.lt_log2_self
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    simp [this]
  · rw [coeff_toPoly, Nat.testBit_log2 hM]
    simp

lemma exists_toPoly_aux (d : ℕ) :
    ∀ q : (ZMod 2)[X], (∀ j, d ≤ j → q.coeff j = 0) → ∃ m < 2 ^ d, q = toPoly m := by
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, by norm_num, ?_⟩
    ext j; simp [hq j (Nat.zero_le _), coeff_toPoly]
  | succ d ih =>
    intro q hq
    obtain ⟨m', hm', hq'⟩ := ih q.divX (fun j hj => by rw [coeff_divX]; exact hq _ (by omega))
    have hc : ∀ x : ZMod 2, C x = if x = 1 then 1 else 0 := by
      intro x
      have h : x = 0 ∨ x = 1 := by revert x; decide
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases h with rfl | rfl <;> simp [h01]
    refine ⟨(if q.coeff 0 = 1 then 1 else 0) + 2 * m', ?_, ?_⟩
    · rw [pow_succ]; split_ifs <;> omega
    · rw [toPoly_split]
      have h1 := Polynomial.divX_mul_X_add q
      have h2 : (((if q.coeff 0 = 1 then 1 else 0) + 2 * m') % 2 = 1) ↔ q.coeff 0 = 1 := by
        split_ifs with h <;> simp [h] <;> omega
      have h3 : ((if q.coeff 0 = 1 then 1 else 0) + 2 * m') / 2 = m' := by
        split_ifs <;> omega
      rw [h3]
      conv_lhs => rw [← h1]
      rw [hq', hc]
      by_cases h : q.coeff 0 = 1
      · simp [h2.mpr h, h]; ring
      · have : ¬ ((if q.coeff 0 = 1 then 1 else 0) + 2 * m') % 2 = 1 := fun hh => h (h2.mp hh)
        simp [this, h]; ring

lemma exists_toPoly (d : ℕ) (q : (ZMod 2)[X]) (hq : q.natDegree < d) :
    ∃ m < 2 ^ d, q = toPoly m :=
  exists_toPoly_aux d q fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end CFSG.LeanEval.Ore.ExcResidue.MatCover
