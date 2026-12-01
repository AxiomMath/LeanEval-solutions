module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.PolyL
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Base-3 codes of polynomials over `ZMod 3`

`unpack3 m` = the base-3 digits of `m` (little endian); `toPoly3 m` the polynomial with these
coefficients.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

@[expose] def unpackF : ℕ → ℕ → List (ZMod 3)
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else ((m % 3 : ℕ) : ZMod 3) :: unpackF k (m / 3)

@[expose] def unpack3 (m : ℕ) : List (ZMod 3) := unpackF 10 m

@[expose] def toPoly3 (m : ℕ) : (ZMod 3)[X] := toPolyL (unpack3 m)

lemma unpackF_succ (k m : ℕ) : unpackF (k + 1) m =
    if m = 0 then [] else ((m % 3 : ℕ) : ZMod 3) :: unpackF k (m / 3) := rfl

lemma unpackF_zero (k : ℕ) : unpackF k 0 = [] := by cases k <;> simp [unpackF]

lemma unpackF_fuel : ∀ k m, m < 3 ^ k → unpackF (k + 1) m = unpackF k m := by
  intro k
  induction k with
  | zero => intro m hm; have : m = 0 := by simpa using hm
            subst this; simp [unpackF]
  | succ k ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [unpackF_zero]
    · rw [unpackF_succ (k + 1) m, unpackF_succ k m, if_neg h0, if_neg h0,
        ih (m / 3) (by rw [pow_succ] at hm; omega)]

lemma unpackF_fuel' (k m : ℕ) (hm : m < 3 ^ k) : ∀ j, unpackF (k + j) m = unpackF k m := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, unpackF_fuel (k + j) m (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))), ih]

lemma unpack3_eq (k m : ℕ) (hk : k ≤ 10) (hm : m < 3 ^ k) : unpack3 m = unpackF k m := by
  have := unpackF_fuel' k m hm (10 - k)
  rwa [show k + (10 - k) = 10 by omega] at this

lemma toPoly3_cons (m : ℕ) (hm : m < 3 ^ 10) :
    toPoly3 m = C ((m % 3 : ℕ) : ZMod 3) + X * toPoly3 (m / 3) := by
  by_cases h0 : m = 0
  · subst h0; simp [toPoly3, unpack3, unpackF, toPolyL]
  · have h1 : unpack3 m = ((m % 3 : ℕ) : ZMod 3) :: unpackF 9 (m / 3) := by
      simp only [unpack3, unpackF, h0, if_false]
    have h2 : unpack3 (m / 3) = unpackF 9 (m / 3) := unpack3_eq 9 (m / 3) (by norm_num) (by
      rw [show (3 : ℕ) ^ 10 = 3 * 3 ^ 9 by norm_num] at hm; omega)
    simp only [toPoly3, h1, toPolyL, h2]

lemma getLast_unpackF (k m : ℕ) (hm : m < 3 ^ k) (h0 : m ≠ 0) :
    ∃ x : ZMod 3, (unpackF k m).getLast? = some x ∧ x ≠ 0 := by
  induction k generalizing m with
  | zero => simp at hm; omega
  | succ k ih =>
    rw [unpackF_succ, if_neg h0]
    by_cases h3 : m / 3 = 0
    · have hm3 : m < 3 := by omega
      rw [h3, unpackF_zero]
      refine ⟨_, rfl, ?_⟩
      have : m % 3 = m := Nat.mod_eq_of_lt hm3
      rw [this]
      intro h
      have h' : ((m : ℕ) : ZMod 3) = 0 := h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have : 3 ∣ m := h'
      omega
    · obtain ⟨x, hx, hx0⟩ := ih (m / 3) (by rw [pow_succ] at hm; omega) h3
      refine ⟨x, ?_, hx0⟩
      rw [List.getLast?_cons, hx]
      rfl

lemma natDegree_toPoly3 (m : ℕ) (h0 : m ≠ 0) (hm : m < 3 ^ 10) :
    (toPoly3 m).natDegree = (unpack3 m).length - 1 := by
  obtain ⟨x, hx, hx0⟩ := getLast_unpackF 10 m hm h0
  have hne : unpack3 m ≠ [] := by
    intro h; unfold unpack3 at h; rw [h] at hx; simp at hx
  refine natDegree_toPolyL _ hne ?_
  change (unpack3 m).getLast? = some x at hx
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at hx
  have := Option.some.inj hx
  rw [this]; exact hx0

lemma toPoly3_zero : toPoly3 0 = 0 := by simp [toPoly3, unpack3, unpackF_zero, toPolyL]

lemma exists_toPoly3_aux (d : ℕ) (hd : d ≤ 10) :
    ∀ q : (ZMod 3)[X], (∀ j, d ≤ j → q.coeff j = 0) → ∃ m < 3 ^ d, q = toPoly3 m := by
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, by norm_num, ?_⟩
    have : q = 0 := by ext j; simp [hq j (Nat.zero_le _)]
    rw [this, toPoly3_zero]
  | succ d ih =>
    intro q hq
    obtain ⟨m', hm', hq'⟩ := ih (by omega) q.divX (fun j hj => by
      rw [coeff_divX]; exact hq _ (by omega))
    have hc : (q.coeff 0).val < 3 := ZMod.val_lt _
    have hlt : (q.coeff 0).val + 3 * m' < 3 ^ (d + 1) := by rw [pow_succ]; omega
    refine ⟨(q.coeff 0).val + 3 * m', hlt, ?_⟩
    have h10 : (q.coeff 0).val + 3 * m' < 3 ^ 10 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hd)
    rw [toPoly3_cons _ h10]
    have h1 : ((q.coeff 0).val + 3 * m') % 3 = (q.coeff 0).val := by omega
    have h2 : ((q.coeff 0).val + 3 * m') / 3 = m' := by omega
    rw [h1, h2, ZMod.natCast_zmod_val, ← hq']
    have := Polynomial.divX_mul_X_add q
    rw [mul_comm] at this
    conv_lhs => rw [← this]
    ring

lemma exists_toPoly3 (q : (ZMod 3)[X]) (hq : q.natDegree < 9) : ∃ m < 3 ^ 9, q = toPoly3 m :=
  exists_toPoly3_aux 9 (by norm_num) q fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end CFSG.LeanEval.Ore.ExcResidue.F3
