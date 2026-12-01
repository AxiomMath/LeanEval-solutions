module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.NormLemma
public import Mathlib.Tactic.Group

/-!
# The 2-refinement (L2)

A 2-power-order element `h`, normalising `⟨y⟩` and not centralising `y`, yields an involution
`b` commuting with whatever `h` commutes with, and either inverting or centralising `y`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

theorem two_refine {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {y z h : G}
    (hy : orderOf y = p) {j : ℕ} (hh : orderOf h = 2 ^ j) (hz : h * z = z * h)
    (hn : h * y * h⁻¹ ∈ Subgroup.zpowers y) (hnc : h * y ≠ y * h) :
    ∃ b : G, orderOf b = 2 ∧ b * z = z * b ∧ (b * y * b⁻¹ = y⁻¹ ∨ b * y = y * b) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hn
  have hk' : h * y * h⁻¹ = y ^ k := hk.symm
  have iff_cast : ∀ m1 m2 : ℤ, y ^ m1 = y ^ m2 ↔ (m1 : ZMod p) = m2 := by
    intro m1 m2
    rw [zpow_eq_zpow_iff_modEq, hy, ZMod.intCast_eq_intCast_iff]
  have act : ∀ i : ℕ, h ^ i * y * (h ^ i)⁻¹ = y ^ (k ^ i) := fun i => conj_pow_zpow hk' i
  have hinv : y⁻¹ ≠ y := by
    intro h2
    have : y ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h2]; simp
    have := orderOf_dvd_of_pow_eq_one this
    rw [hy] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  set κ : ZMod p := (k : ZMod p) with hκ
  have hκj : κ ^ (2 ^ j) = 1 := by
    have h1 := act (2 ^ j)
    have e : h ^ (2 ^ j) = 1 := by rw [← hh]; exact pow_orderOf_eq_one h
    rw [e] at h1
    simp only [one_mul, inv_one, mul_one] at h1
    have h2 : y ^ (1 : ℤ) = y ^ (k ^ (2 ^ j)) := by rw [zpow_one]; exact h1
    have := (iff_cast _ _).1 h2
    push_cast at this
    exact this.symm
  have hκ1 : κ ≠ 1 := by
    intro h1
    apply hnc
    have : y ^ k = y ^ (1 : ℤ) := (iff_cast _ _).2 (by simpa using h1)
    rw [zpow_one] at this
    rw [this] at hk'
    calc h * y = h * y * h⁻¹ * h := by group
      _ = y * h := by rw [hk']
  obtain ⟨c, hc, hcN⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hκj)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [pow_zero, orderOf_eq_one_iff] at hcN
    exact hκ1 hcN
  set ε := κ ^ (2 ^ (c - 1)) with hε
  have hε2 : ε ^ 2 = 1 := by
    rw [hε, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0), ← hcN]
    exact pow_orderOf_eq_one κ
  have hε1 : ε ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hcN]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hεm : ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by ring_nf; rw [hε2]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hε1
    · exact eq_neg_of_add_eq_zero_left h1
  set b0 := h ^ (2 ^ (c - 1)) with hb0
  have hb0y : b0 * y * b0⁻¹ = y⁻¹ := by
    rw [hb0, act, ← zpow_neg_one]
    apply (iff_cast _ _).2
    push_cast
    rw [← hκ, ← hε, hεm]
  have hb0z : b0 * z = z * b0 := (show Commute h z from hz).pow_left _ |>.eq
  have hb0o : b0 ^ (2 ^ j) = 1 := by
    rw [hb0, ← pow_mul, mul_comm, pow_mul, ← hh, pow_orderOf_eq_one, one_pow]
  obtain ⟨m, hm, hmo⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hb0o)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hmo
    rw [hmo] at hb0y
    simp at hb0y
    exact hinv hb0y.symm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨b0, by rw [hmo]; simp, hb0z, Or.inl hb0y⟩
  · have hm2 : 2 ≤ m := by omega
    refine ⟨b0 ^ (2 ^ (m - 1)), ?_, ((show Commute b0 z from hb0z).pow_left _).eq, Or.inr ?_⟩
    · rw [orderOf_pow' _ (by positivity), hmo, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
        show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ']; congr 1; omega]
      exact Nat.mul_div_cancel _ (by positivity)
    · have h1 : b0 ^ (2 ^ (m - 1)) * y * (b0 ^ (2 ^ (m - 1)))⁻¹ = y := by
        rw [hb0, ← pow_mul, act]
        have h3 := (iff_cast (k ^ (2 ^ (c - 1) * 2 ^ (m - 1))) 1).2 (by
          push_cast
          rw [← hκ, pow_mul, ← hε, show 2 ^ (m - 1) = 2 * 2 ^ (m - 2) by
            rw [← pow_succ']; congr 1; omega, pow_mul, hε2, one_pow])
        rwa [zpow_one] at h3
      calc b0 ^ (2 ^ (m - 1)) * y = b0 ^ (2 ^ (m - 1)) * y * (b0 ^ (2 ^ (m - 1)))⁻¹ *
            b0 ^ (2 ^ (m - 1)) := by group
        _ = y * b0 ^ (2 ^ (m - 1)) := by rw [h1]

end CFSG.LeanEval.Ore.M.BigPair
