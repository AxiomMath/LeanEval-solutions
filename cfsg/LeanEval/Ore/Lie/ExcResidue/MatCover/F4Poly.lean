module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Polynomial.Div

/-!
# Bitmask model of `GF4[X]`

A polynomial is a pair of bitmasks `(lo, hi)`; the coefficient of `X^i` is
`lo_i + hi_i * ω` (codes `0, 1, ω, ω² = ω + 1` = `(0,0), (1,0), (0,1), (1,1)`).
Addition is `xor` on both masks, multiplication by `X` doubles both.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover4

/-- Coefficient `i` of the pair `(lo, hi)`. -/
@[expose] def cf (lo hi i : ℕ) : GF4 :=
  match lo.testBit i, hi.testBit i with
  | false, false => GF4.z
  | true, false => GF4.o
  | false, true => GF4.w
  | true, true => GF4.v

@[expose] def toPoly4 (lo hi : ℕ) : GF4[X] :=
  ∑ i ∈ Finset.range (lo + hi), C (cf lo hi i) * X ^ i

lemma testBit_false_of_lt {m j : ℕ} (h : m ≤ j) : m.testBit j = false := by
  apply Nat.testBit_eq_false_of_lt
  calc m < 2 ^ m := Nat.lt_two_pow_self
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h

lemma coeff_toPoly4 (lo hi j : ℕ) : (toPoly4 lo hi).coeff j = cf lo hi j := by
  unfold toPoly4
  rw [Polynomial.finset_sum_coeff]
  by_cases hj : j < lo + hi
  · simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (lo + hi)) j]
    simp [hj]
  · have h1 : lo.testBit j = false := testBit_false_of_lt (by omega)
    have h2 : hi.testBit j = false := testBit_false_of_lt (by omega)
    have hc : cf lo hi j = GF4.z := by simp [cf, h1, h2]
    rw [hc]
    apply Finset.sum_eq_zero
    intro i hi'
    have : j ≠ i := by have := Finset.mem_range.mp hi'; omega
    simp [coeff_C_mul_X_pow, this]

lemma toPoly4_ext {p : GF4[X]} {lo hi : ℕ} (h : ∀ j, p.coeff j = cf lo hi j) :
    p = toPoly4 lo hi := by
  ext j; rw [h, coeff_toPoly4]

lemma cf_succ (lo hi j : ℕ) : cf lo hi (j + 1) = cf (lo / 2) (hi / 2) j := by
  simp [cf, Nat.testBit_succ]

lemma cf_zero (lo hi : ℕ) : cf lo hi 0 = cf (lo % 2) (hi % 2) 0 := by
  simp [cf, Nat.testBit_zero]

lemma toPoly4_split (lo hi : ℕ) :
    toPoly4 lo hi = C (cf lo hi 0) + X * toPoly4 (lo / 2) (hi / 2) := by
  ext j
  rcases j with _ | j
  · rw [coeff_add, coeff_toPoly4, coeff_C_zero, coeff_X_mul_zero, add_zero]
  · rw [coeff_add, coeff_toPoly4, coeff_X_mul, coeff_toPoly4, cf_succ, coeff_C]
    simp

lemma cf_xor (a b c d j : ℕ) : cf (a ^^^ b) (c ^^^ d) j = cf a c j + cf b d j := by
  unfold cf
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> cases d.testBit j <;> decide

lemma toPoly4_xor (a b c d : ℕ) :
    toPoly4 (a ^^^ b) (c ^^^ d) = toPoly4 a c + toPoly4 b d := by
  ext j
  rw [coeff_add, coeff_toPoly4, coeff_toPoly4, coeff_toPoly4, cf_xor]

lemma toPoly4_mul_two (a b : ℕ) : toPoly4 (a * 2) (b * 2) = X * toPoly4 a b := by
  rw [toPoly4_split]
  have : cf (a * 2) (b * 2) 0 = GF4.z := by simp [cf, Nat.testBit_zero]
  rw [this]
  simp [GF4.z_eq_zero]

lemma toPoly4_zero : toPoly4 0 0 = 0 := by simp [toPoly4]

lemma toPoly4_one : toPoly4 1 0 = 1 := by
  rw [toPoly4_split]
  have : cf 1 0 0 = GF4.o := by simp [cf]
  simp [this, toPoly4_zero]

/-- Scalar multiple of the pair `(lo, hi)`. -/
@[expose] def smul4 (d : GF4) (lo hi : ℕ) : ℕ × ℕ :=
  match d with
  | .z => (0, 0)
  | .o => (lo, hi)
  | .w => (hi, lo ^^^ hi)
  | .v => (lo ^^^ hi, lo)

lemma cf_smul4 (d : GF4) (lo hi j : ℕ) :
    cf (smul4 d lo hi).1 (smul4 d lo hi).2 j = d * cf lo hi j := by
  cases d <;> cases h1 : lo.testBit j <;> cases h2 : hi.testBit j <;>
    simp [cf, smul4, Nat.testBit_xor, h1, h2] <;> decide

lemma toPoly4_smul4 (d : GF4) (lo hi : ℕ) :
    toPoly4 (smul4 d lo hi).1 (smul4 d lo hi).2 = C d * toPoly4 lo hi := by
  ext j
  rw [coeff_toPoly4, coeff_C_mul, coeff_toPoly4, cf_smul4]

/-- Carry-less product with fuel. -/
@[expose] def pmulF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _ => (0, 0)
  | k + 1, alo, ahi, blo, bhi =>
    let s := smul4 (cf blo bhi 0) alo ahi
    let r := pmulF k (alo * 2) (ahi * 2) (blo / 2) (bhi / 2)
    (s.1 ^^^ r.1, s.2 ^^^ r.2)

@[expose] def pmul4 (a b : ℕ × ℕ) : ℕ × ℕ := pmulF 32 a.1 a.2 b.1 b.2

lemma toPoly4_pmulF (k : ℕ) : ∀ alo ahi blo bhi : ℕ, blo < 2 ^ k → bhi < 2 ^ k →
    toPoly4 (pmulF k alo ahi blo bhi).1 (pmulF k alo ahi blo bhi).2 =
      toPoly4 alo ahi * toPoly4 blo bhi := by
  induction k with
  | zero =>
    intro alo ahi blo bhi h1 h2
    have e1 : blo = 0 := by simpa using h1
    have e2 : bhi = 0 := by simpa using h2
    subst e1; subst e2; simp [pmulF, toPoly4_zero]
  | succ k ih =>
    intro alo ahi blo bhi h1 h2
    simp only [pmulF]
    rw [toPoly4_xor, toPoly4_smul4,
      ih (alo * 2) (ahi * 2) (blo / 2) (bhi / 2) (by rw [pow_succ] at h1; omega)
        (by rw [pow_succ] at h2; omega), toPoly4_mul_two, toPoly4_split blo bhi]
    ring

lemma toPoly4_pmul4 (a b : ℕ × ℕ) (h1 : b.1 < 2 ^ 32) (h2 : b.2 < 2 ^ 32) :
    toPoly4 (pmul4 a b).1 (pmul4 a b).2 = toPoly4 a.1 a.2 * toPoly4 b.1 b.2 :=
  toPoly4_pmulF 32 _ _ _ _ h1 h2

/-- Bits of a coefficient. -/
@[expose] def cb : GF4 → ℕ × ℕ
  | .z => (0, 0)
  | .o => (1, 0)
  | .w => (0, 1)
  | .v => (1, 1)

lemma exists_toPoly4_aux (d : ℕ) :
    ∀ q : GF4[X], (∀ j, d ≤ j → q.coeff j = 0) → ∃ lo hi, lo < 2 ^ d ∧ hi < 2 ^ d ∧
      q = toPoly4 lo hi := by
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, 0, by norm_num, by norm_num, ?_⟩
    ext j; simp [hq j (Nat.zero_le _), coeff_toPoly4, cf, GF4.z_eq_zero]
  | succ d ih =>
    intro q hq
    obtain ⟨lo', hi', h1, h2, hq'⟩ :=
      ih q.divX (fun j hj => by rw [coeff_divX]; exact hq _ (by omega))
    refine ⟨(cb (q.coeff 0)).1 + 2 * lo', (cb (q.coeff 0)).2 + 2 * hi', ?_, ?_, ?_⟩
    · rw [pow_succ]; cases q.coeff 0 <;> simp [cb] <;> omega
    · rw [pow_succ]; cases q.coeff 0 <;> simp [cb] <;> omega
    · rw [toPoly4_split]
      have h3 : ((cb (q.coeff 0)).1 + 2 * lo') / 2 = lo' := by
        cases q.coeff 0 <;> simp [cb] <;> omega
      have h4 : ((cb (q.coeff 0)).2 + 2 * hi') / 2 = hi' := by
        cases q.coeff 0 <;> simp [cb] <;> omega
      have h5 : cf ((cb (q.coeff 0)).1 + 2 * lo') ((cb (q.coeff 0)).2 + 2 * hi') 0 =
          q.coeff 0 := by
        cases q.coeff 0 <;> simp [cb, cf, Nat.testBit_zero]
      rw [h3, h4, h5, ← hq']
      have := Polynomial.divX_mul_X_add q
      conv_lhs => rw [← this]
      ring

lemma exists_toPoly4 (d : ℕ) (q : GF4[X]) (hq : q.natDegree < d) :
    ∃ lo hi, lo < 2 ^ d ∧ hi < 2 ^ d ∧ q = toPoly4 lo hi :=
  exists_toPoly4_aux d q fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end CFSG.LeanEval.Ore.ExcResidue.MatCover4
