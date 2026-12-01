module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Tree
public import Mathlib.Data.List.GetD

/-!
# M-3B P9: the block store `(Wf, cur)` used by `goT`
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

theorem digit_add_low {P r j cur w : ℕ} (hP : 0 < P) (hj : j < r) :
    digit P (cur + P ^ r * w) j = digit P cur j := by
  unfold digit
  obtain ⟨t, rfl⟩ : ∃ t, r = j + 1 + t := ⟨r - j - 1, by omega⟩
  have hpj : 0 < P ^ j := pow_pos hP j
  have e : P ^ (j + 1 + t) * w = P ^ j * (P * (P ^ t * w)) := by ring
  rw [e, Nat.add_mul_div_left _ _ hpj, Nat.add_mul_mod_self_left]

theorem digit_add_at {P r cur w : ℕ} (hP : 0 < P) (hc : cur < P ^ r) (hw : w < P) :
    digit P (cur + P ^ r * w) r = w := by
  unfold digit
  have hpr : 0 < P ^ r := pow_pos hP r
  rw [Nat.add_mul_div_left _ _ hpr, Nat.div_eq_of_lt hc, zero_add, Nat.mod_eq_of_lt hw]

theorem upd_vecAt {P : ℕ} (hP : 0 < P) (Wf : List ℕ) (cur n w : ℕ) (hc : cur < P ^ (n % 256))
    (hw : w < P) :
    (∀ q, q < n → vecAt P (upd P Wf cur n w).1 (upd P Wf cur n w).2 (n + 1) q =
      vecAt P Wf cur n q) ∧
    vecAt P (upd P Wf cur n w).1 (upd P Wf cur n w).2 (n + 1) n = w ∧
    (upd P Wf cur n w).2 < P ^ ((n + 1) % 256) := by
  have hlt : cur + P ^ (n % 256) * w < P ^ (n % 256 + 1) := by
    rw [pow_succ]
    have : P ^ (n % 256) * w + P ^ (n % 256) ≤ P ^ (n % 256) * P := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
    omega
  by_cases h : n % 256 + 1 = 256
  · have hn : (n + 1) / 256 = n / 256 + 1 := by omega
    have hn' : (n + 1) % 256 = 0 := by omega
    simp only [upd, h, if_true, hn', pow_zero]
    refine ⟨?_, ?_, by omega⟩
    · intro q hq
      unfold vecAt
      by_cases hqb : q / 256 < n / 256
      · have : q / 256 < n / 256 + 1 := by omega
        simp only [hn, this, hqb, if_true]
        have e : n / 256 + 1 - 1 - q / 256 = (n / 256 - 1 - q / 256) + 1 := by omega
        rw [e]; rfl
      · have hq1 : q / 256 = n / 256 := by omega
        have : q / 256 < n / 256 + 1 := by omega
        simp only [hn, this, hqb, if_true, if_false]
        have e : n / 256 + 1 - 1 - q / 256 = 0 := by omega
        rw [e]
        show digit P (cur + P ^ (n % 256) * w) (q % 256) = digit P cur (q % 256)
        exact digit_add_low hP (by omega)
    · unfold vecAt
      have : n / 256 < n / 256 + 1 := by omega
      simp only [hn, this, if_true]
      have e : n / 256 + 1 - 1 - n / 256 = 0 := by omega
      rw [e]
      show digit P (cur + P ^ (n % 256) * w) (n % 256) = w
      exact digit_add_at hP hc hw
  · have hn : (n + 1) / 256 = n / 256 := by omega
    have hn' : (n + 1) % 256 = n % 256 + 1 := by omega
    simp only [upd, h, if_false, hn, hn']
    refine ⟨?_, ?_, hlt⟩
    · intro q hq
      unfold vecAt
      simp only [hn]
      by_cases hqb : q / 256 < n / 256
      · simp only [hqb, if_true]
      · have hq1 : q / 256 = n / 256 := by omega
        simp only [hqb, if_false]
        exact digit_add_low hP (by omega)
    · unfold vecAt
      simp only [hn, lt_irrefl, if_false]
      exact digit_add_at hP hc hw

theorem mtest_mset (M i j : ℕ) : mtest (mset M i) j = (mtest M j || decide (i = j)) := by
  unfold mtest mset
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem mtest_init (ix i : ℕ) : mtest (mset 0 ix) i = true ↔ ix = i := by
  rw [mtest_mset]
  simp [mtest]

end CFSG.LeanEval.Ore.M3B
