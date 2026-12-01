module

public import LeanEval.Ore.Sporadic.Local.Cyclic

/-!
# `z` is not conjugate to `z⁻¹` by Sylow arithmetic

If `z` has odd prime order `p` with `p ∥ |G|`, and the only index `e ∣ p - 1` compatible with
Sylow's congruence is odd, then no element inverts `z`.
-/

public section

namespace CFSG.LeanEval.Ore.Rank

open CFSG.LeanEval.Ore.Cyclic Subgroup

variable {G : Type*} [Group G]

/-- An element `z` of prime order `p ≠ 2` with `p² ∤ |G|` and given centraliser order is not conjugate
to `z⁻¹` when the Sylow arithmetic (`c * e ∣ |G|` for `e ∣ p-1`) forces `(-1)^e ≠ 1 (mod p)`. -/
theorem not_isConj_inv_of_arith [Finite G] {z : G} {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : orderOf z = p) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    (hc : Nat.card (centralizer ({z} : Set G)) = c)
    (h : ∀ e ∈ (p - 1).divisors, c * e ∣ Nat.card G →
      (Nat.card G / (c * e)) % p = 1 → e % 2 = 1) :
    ¬ IsConj z z⁻¹ := by
  rintro ⟨u, hu⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hu' : (u : G) * z = z⁻¹ * u := hu.eq
  have hzp : z ^ (p - 1) = z⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hp.one_le, ← hz, pow_orderOf_eq_one]
  have hx : (u : G) * z * (u : G)⁻¹ = z ^ (p - 1) := by
    rw [hu', hzp]; group
  obtain ⟨e, i, he, hord, hcard, hi⟩ := sylow_normalizer_arith hp hz hnd hx
  have h2 : orderOf (((p - 1 : ℕ) : ZMod p)) = 2 := by
    have : (((p - 1 : ℕ) : ZMod p)) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]; simp
    rw [this, orderOf_neg_one, if_neg]
    rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [h2] at hord
  rw [hc] at hcard
  have hdiv : c * e ∣ Nat.card G := ⟨i, by rw [← hcard]⟩
  have hne : c * e ≠ 0 := by
    intro h0
    have := Nat.card_pos (α := G)
    rw [← hcard, h0] at this
    simp at this
  have hq : Nat.card G / (c * e) = i := by
    rw [← hcard, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hne)]
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have := h e (Nat.mem_divisors.2 ⟨he, hpos.ne'⟩) hdiv (by rw [hq]; exact hi)
  omega

/-- `z` is not conjugate to `z ^ k` when the Sylow arithmetic forces `k ^ e ≠ 1 (mod p)` for every
admissible `e`. -/
theorem not_isConj_pow_of_arith [Finite G] {z : G} {p c k : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    (hc : Nat.card (centralizer ({z} : Set G)) = c)
    (h : ∀ e ∈ (p - 1).divisors, c * e ∣ Nat.card G →
      (Nat.card G / (c * e)) % p = 1 → k ^ e % p ≠ 1) :
    ¬ IsConj z (z ^ k) := by
  rintro ⟨u, hu⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hu' : (u : G) * z = z ^ k * u := hu.eq
  have hx : (u : G) * z * (u : G)⁻¹ = z ^ k := by rw [hu']; group
  obtain ⟨e, i, he, hord, hcard, hi⟩ := sylow_normalizer_arith hp hz hnd hx
  rw [hc] at hcard
  have hne : c * e ≠ 0 := by
    intro h0
    have := Nat.card_pos (α := G)
    rw [← hcard, h0] at this
    simp at this
  have hdiv : c * e ∣ Nat.card G := ⟨i, by rw [← hcard]⟩
  have hq : Nat.card G / (c * e) = i := by
    rw [← hcard, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hne)]
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hk : ((k : ℕ) : ZMod p) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.1 hord
  have hk' : k ^ e % p = 1 := by
    have : ((k ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact hk
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, Nat.one_mod_eq_one.2 hp.one_lt.ne']
  exact h e (Nat.mem_divisors.2 ⟨he, hpos.ne'⟩) hdiv (by rw [hq]; exact hi) hk'

/-- `Th`: an element of order 31 with `|C(z)| ≤ 31` is not conjugate to its inverse
(`|Th| = 90745943887872000`; the only admissible `e` is `15`). -/
theorem th_not_isConj_31 [Finite G] (hG : Nat.card G = 90745943887872000) {z : G}
    (hz : orderOf z = 31) (hc : Nat.card (centralizer ({z} : Set G)) ≤ 31) :
    ¬ IsConj z z⁻¹ := by
  have h31 : 31 ∣ Nat.card (centralizer ({z} : Set G)) := by
    rw [← hz]; exact orderOf_dvd_card_centralizer_of_commute (Commute.refl z)
  have hc0 : Nat.card (centralizer ({z} : Set G)) = 31 :=
    le_antisymm hc (Nat.le_of_dvd Nat.card_pos h31)
  refine not_isConj_inv_of_arith (by decide +kernel : Nat.Prime 31) (by norm_num) hz ?_ hc0 ?_
  · rw [hG]; norm_num
  · rw [hG]; decide +kernel

/-- `HN`: an element of order 19 with `|C(z)| ≤ 19` is not conjugate to its inverse
(`|HN| = 273030912000000`; the only admissible `e` is `9`). -/
theorem hn_not_isConj_19 [Finite G] (hG : Nat.card G = 273030912000000) {z : G}
    (hz : orderOf z = 19) (hc : Nat.card (centralizer ({z} : Set G)) ≤ 19) :
    ¬ IsConj z z⁻¹ := by
  have h19 : 19 ∣ Nat.card (centralizer ({z} : Set G)) := by
    rw [← hz]; exact orderOf_dvd_card_centralizer_of_commute (Commute.refl z)
  have hc0 : Nat.card (centralizer ({z} : Set G)) = 19 :=
    le_antisymm hc (Nat.le_of_dvd Nat.card_pos h19)
  refine not_isConj_inv_of_arith (by decide +kernel : Nat.Prime 19) (by norm_num) hz ?_ hc0 ?_
  · rw [hG]; norm_num
  · rw [hG]; decide +kernel

end CFSG.LeanEval.Ore.Rank
