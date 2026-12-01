module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.PolyL
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF16
public import Mathlib.Algebra.Polynomial.Div

/-!
# Base-16 codes of polynomials over `GF16`

`unpack16 m` = the base-16 digits of `m` (little endian) as elements of `GF16`; `toPoly16 m` the
polynomial with these coefficients.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.F16

lemma ofN_v (c : GF16) : GF16.ofN c.v.val = c := by
  cases c with
  | mk v => simp [GF16.ofN, Nat.mod_eq_of_lt v.2]

lemma ofN_ne_zero {m : ℕ} (h0 : 0 < m) (h16 : m < 16) : GF16.ofN m ≠ 0 := by
  intro h
  have : (GF16.ofN m).v = (0 : GF16).v := by rw [h]
  simp only [GF16.ofN, show (0 : GF16) = GF16.ofN 0 from rfl] at this
  have := congrArg Fin.val this
  simp [Nat.mod_eq_of_lt h16] at this
  omega

@[expose] def unpackF : ℕ → ℕ → List GF16
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else GF16.ofN (m % 16) :: unpackF k (m / 16)

@[expose] def unpack16 (m : ℕ) : List GF16 := unpackF 5 m

@[expose] def toPoly16 (m : ℕ) : GF16[X] := toPolyL (unpack16 m)

lemma unpackF_succ (k m : ℕ) : unpackF (k + 1) m =
    if m = 0 then [] else GF16.ofN (m % 16) :: unpackF k (m / 16) := rfl

lemma unpackF_zero (k : ℕ) : unpackF k 0 = [] := by cases k <;> simp [unpackF]

lemma unpackF_fuel : ∀ k m, m < 16 ^ k → unpackF (k + 1) m = unpackF k m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this; simp [unpackF]
  | succ k ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [unpackF_zero]
    · rw [unpackF_succ (k + 1) m, unpackF_succ k m, if_neg h0, if_neg h0,
        ih (m / 16) (by rw [pow_succ] at hm; omega)]

lemma unpackF_fuel' (k m : ℕ) (hm : m < 16 ^ k) : ∀ j, unpackF (k + j) m = unpackF k m := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, unpackF_fuel (k + j) m
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))), ih]

lemma unpack16_eq (k m : ℕ) (hk : k ≤ 5) (hm : m < 16 ^ k) : unpack16 m = unpackF k m := by
  have := unpackF_fuel' k m hm (5 - k)
  rwa [show k + (5 - k) = 5 by omega] at this

lemma toPoly16_cons (m : ℕ) (hm : m < 16 ^ 5) :
    toPoly16 m = C (GF16.ofN (m % 16)) + X * toPoly16 (m / 16) := by
  by_cases h0 : m = 0
  · subst h0
    have : GF16.ofN 0 = 0 := rfl
    simp [toPoly16, unpack16, unpackF, toPolyL, this]
  · have h1 : unpack16 m = GF16.ofN (m % 16) :: unpackF 4 (m / 16) := by
      simp only [unpack16, unpackF, h0, if_false]
    have h2 : unpack16 (m / 16) = unpackF 4 (m / 16) := unpack16_eq 4 (m / 16) (by norm_num) (by
      rw [show (16 : ℕ) ^ 5 = 16 * 16 ^ 4 by norm_num] at hm; omega)
    simp only [toPoly16, h1, toPolyL, h2]

lemma getLast_unpackF (k m : ℕ) (hm : m < 16 ^ k) (h0 : m ≠ 0) :
    ∃ x : GF16, (unpackF k m).getLast? = some x ∧ x ≠ 0 := by
  induction k generalizing m with
  | zero => simp at hm; omega
  | succ k ih =>
    rw [unpackF_succ, if_neg h0]
    by_cases h3 : m / 16 = 0
    · have hm3 : m < 16 := by omega
      rw [h3, unpackF_zero]
      refine ⟨_, rfl, ?_⟩
      rw [Nat.mod_eq_of_lt hm3]
      exact ofN_ne_zero (by omega) hm3
    · obtain ⟨x, hx, hx0⟩ := ih (m / 16) (by rw [pow_succ] at hm; omega) h3
      refine ⟨x, ?_, hx0⟩
      rw [List.getLast?_cons, hx]
      rfl

lemma natDegree_toPoly16 (m : ℕ) (h0 : m ≠ 0) (hm : m < 16 ^ 5) :
    (toPoly16 m).natDegree = (unpack16 m).length - 1 := by
  obtain ⟨x, hx, hx0⟩ := getLast_unpackF 5 m hm h0
  have hne : unpack16 m ≠ [] := by
    intro h; unfold unpack16 at h; rw [h] at hx; simp at hx
  refine natDegree_toPolyL _ hne ?_
  change (unpack16 m).getLast? = some x at hx
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at hx
  have := Option.some.inj hx
  rw [this]; exact hx0

lemma toPoly16_zero : toPoly16 0 = 0 := by simp [toPoly16, unpack16, unpackF_zero, toPolyL]

lemma exists_toPoly16_aux (d : ℕ) (hd : d ≤ 5) :
    ∀ q : GF16[X], (∀ j, d ≤ j → q.coeff j = 0) → ∃ m < 16 ^ d, q = toPoly16 m := by
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, by norm_num, ?_⟩
    have : q = 0 := by ext j; simp [hq j (Nat.zero_le _)]
    rw [this, toPoly16_zero]
  | succ d ih =>
    intro q hq
    obtain ⟨m', hm', hq'⟩ := ih (by omega) q.divX (fun j hj => by
      rw [coeff_divX]; exact hq _ (by omega))
    have hc : (q.coeff 0).v.val < 16 := (q.coeff 0).v.2
    have hlt : (q.coeff 0).v.val + 16 * m' < 16 ^ (d + 1) := by rw [pow_succ]; omega
    refine ⟨(q.coeff 0).v.val + 16 * m', hlt, ?_⟩
    have h10 : (q.coeff 0).v.val + 16 * m' < 16 ^ 5 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hd)
    rw [toPoly16_cons _ h10]
    have h1 : ((q.coeff 0).v.val + 16 * m') % 16 = (q.coeff 0).v.val := by omega
    have h2 : ((q.coeff 0).v.val + 16 * m') / 16 = m' := by omega
    rw [h1, h2, ofN_v, ← hq']
    have := Polynomial.divX_mul_X_add q
    rw [mul_comm] at this
    conv_lhs => rw [← this]
    ring

lemma exists_toPoly16 (q : GF16[X]) (hq : q.natDegree < 4) : ∃ m < 16 ^ 4, q = toPoly16 m :=
  exists_toPoly16_aux 4 (by norm_num) q fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end CFSG.LeanEval.Ore.ExcResidue.F16
