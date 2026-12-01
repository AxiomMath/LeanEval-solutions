module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.LinearCombination.Lemmas

set_option maxSynthPendingDepth 3

/-!
# `exp` is a bijection from nilpotents onto `1 + nilpotents` (commutative `ℚ`-algebras)
-/

@[expose] public noncomputable section

namespace KLOS.Link.NilExp

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- `exp a = 1 + a + a² w`, with `w` explicit. -/
theorem exp_eq_explicit (a : B) (k : ℕ) (hk : a ^ k = 0) :
    IsNilpotent.exp a =
      1 + a + a ^ 2 * ∑ i ∈ Finset.range k, (((i + 2).factorial : ℚ)⁻¹) • a ^ i := by
  have hk' : a ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [IsNilpotent.exp_eq_sum hk', Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∑ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℚ)⁻¹) • a ^ (i + 1 + 1) =
      a ^ 2 * ∑ i ∈ Finset.range k, (((i + 2).factorial : ℚ)⁻¹) • a ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm]
    congr 2
    ring
  rw [this]
  simp [add_assoc, add_comm, add_left_comm]

/-- `exp a = 1 + a + a² w`. -/
theorem exp_eq (a : B) (ha : IsNilpotent a) : ∃ w : B, IsNilpotent.exp a = 1 + a + a ^ 2 * w := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨_, exp_eq_explicit a k hk⟩

theorem exp_injOn (a : B) (ha : IsNilpotent a) (h : IsNilpotent.exp a = 1) : a = 0 := by
  obtain ⟨w, hw⟩ := exp_eq a ha
  have h1 : a * (1 + a * w) = 0 := by
    have : (1 : B) + a + a ^ 2 * w = 1 := by rw [← hw, h]
    linear_combination this
  have hu : IsUnit (1 + a * w) := by
    have : IsNilpotent (a * w) := Commute.isNilpotent_mul_right (Commute.all _ _) ha
    simpa [add_comm] using this.isUnit_add_one
  exact hu.mul_right_eq_zero.1 (by rw [mul_comm]; exact h1) |> fun h => h

/-- Surjectivity: every `1 + y`, `y` nilpotent, is `exp x` with `x` nilpotent. -/
theorem exists_exp_eq (m : ℕ) : ∀ y : B, y ^ m = 0 → ∃ x : B, IsNilpotent x ∧
    IsNilpotent.exp x = 1 + y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hy
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · have : (1 : B) = 0 := by simpa using hy
        refine ⟨0, IsNilpotent.zero, ?_⟩
        simp [IsNilpotent.exp_zero, eq_zero_of_zero_eq_one this.symm y]
      · refine ⟨0, IsNilpotent.zero, ?_⟩
        simp at hy
        simp [hy, IsNilpotent.exp_zero]
    · have hyn : IsNilpotent y := ⟨m, hy⟩
      obtain ⟨w, hw⟩ := exp_eq (-y) hyn.neg
      -- y' = (1+y) exp(-y) - 1 = y² t
      have hy' : ∃ t : B, (1 + y) * IsNilpotent.exp (-y) - 1 = y ^ 2 * t := by
        refine ⟨(1 + y) * w - 1, ?_⟩
        rw [hw]; ring
      obtain ⟨t, ht⟩ := hy'
      set m' := (m + 1) / 2 with hm'
      have hlt : m' < m := by omega
      have hpow : ((1 + y) * IsNilpotent.exp (-y) - 1) ^ m' = 0 := by
        rw [ht, mul_pow, ← pow_mul]
        have : m ≤ 2 * m' := by omega
        rw [pow_eq_zero_of_le this hy, zero_mul]
      obtain ⟨x', hx'n, hx'⟩ := ih m' hlt _ hpow
      refine ⟨x' + y, Commute.isNilpotent_add (Commute.all _ _) hx'n hyn, ?_⟩
      rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) hx'n hyn, hx']
      have := hyn.exp_neg_mul_exp_self
      calc (1 + ((1 + y) * IsNilpotent.exp (-y) - 1)) * IsNilpotent.exp y
          = (1 + y) * (IsNilpotent.exp (-y) * IsNilpotent.exp y) := by ring
        _ = 1 + y := by rw [this]; ring

/-! ### Versions inside a `ℚ`-subalgebra -/

theorem exp_mem (S : Subalgebra ℚ B) {a : B} (ha : a ∈ S) (hn : IsNilpotent a) :
    IsNilpotent.exp a ∈ S := by
  obtain ⟨k, hk⟩ := hn
  rw [IsNilpotent.exp_eq_sum hk]
  exact S.sum_mem fun i _ => S.smul_mem (S.pow_mem ha i) _

theorem exp_eq_mem (S : Subalgebra ℚ B) (a : B) (ha : a ∈ S) (hn : IsNilpotent a) :
    ∃ w ∈ S, IsNilpotent.exp a = 1 + a + a ^ 2 * w := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨∑ i ∈ Finset.range k, (((i + 2).factorial : ℚ)⁻¹) • a ^ i, ?_, ?_⟩
  · exact S.sum_mem fun i _ => S.smul_mem (S.pow_mem ha i) _
  · exact exp_eq_explicit a k hk

/-- Surjectivity inside a `ℚ`-subalgebra. -/
theorem exists_exp_eq_mem (S : Subalgebra ℚ B) (m : ℕ) : ∀ y ∈ S, y ^ m = 0 →
    ∃ x ∈ S, IsNilpotent x ∧ IsNilpotent.exp x = 1 + y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hyS hy
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · have : (1 : B) = 0 := by simpa using hy
        refine ⟨0, S.zero_mem, IsNilpotent.zero, ?_⟩
        simp [IsNilpotent.exp_zero, eq_zero_of_zero_eq_one this.symm y]
      · refine ⟨0, S.zero_mem, IsNilpotent.zero, ?_⟩
        simp at hy
        simp [hy, IsNilpotent.exp_zero]
    · have hyn : IsNilpotent y := ⟨m, hy⟩
      obtain ⟨w, hwS, hw⟩ := exp_eq_mem S (-y) (S.neg_mem hyS) hyn.neg
      obtain ⟨t, htS, ht⟩ : ∃ t ∈ S, (1 + y) * IsNilpotent.exp (-y) - 1 = y ^ 2 * t := by
        refine ⟨(1 + y) * w - 1, ?_, ?_⟩
        · exact S.sub_mem (S.mul_mem (S.add_mem S.one_mem hyS) hwS) S.one_mem
        · rw [hw]; ring
      set m' := (m + 1) / 2 with hm'
      have hlt : m' < m := by omega
      have hmem : (1 + y) * IsNilpotent.exp (-y) - 1 ∈ S :=
        S.sub_mem (S.mul_mem (S.add_mem S.one_mem hyS) (exp_mem S (S.neg_mem hyS) hyn.neg)) S.one_mem
      have hpow : ((1 + y) * IsNilpotent.exp (-y) - 1) ^ m' = 0 := by
        rw [ht, mul_pow, ← pow_mul]
        have : m ≤ 2 * m' := by omega
        rw [pow_eq_zero_of_le this hy, zero_mul]
      obtain ⟨x', hx'S, hx'n, hx'⟩ := ih m' hlt _ hmem hpow
      refine ⟨x' + y, S.add_mem hx'S hyS, Commute.isNilpotent_add (Commute.all _ _) hx'n hyn, ?_⟩
      rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) hx'n hyn, hx']
      have := hyn.exp_neg_mul_exp_self
      calc (1 + ((1 + y) * IsNilpotent.exp (-y) - 1)) * IsNilpotent.exp y
          = (1 + y) * (IsNilpotent.exp (-y) * IsNilpotent.exp y) := by ring
        _ = 1 + y := by rw [this]; ring

end KLOS.Link.NilExp

end
