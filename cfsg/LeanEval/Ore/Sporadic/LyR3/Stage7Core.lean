module

public import LeanEval.Ore.Sporadic.LyR3.Stage7K

/-!
# Stage 7: the generic core

`g₀` has order 21 with `g₀⁷` conjugate to the 3A element `z`. Every `g` (odd order, primes `≤ 7`) with
`g₀³ ∈ ⟨g⟩` is conjugate into `⟨g₀⟩`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

theorem stage7_core {G : Type*} [Group G] [Finite G] (z g0 : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (hg21 : orderOf g0 = 21) (h49G : ¬ 49 ∣ Nat.card G)
    (h5 : ∀ w : G, orderOf w = 5 → ¬ 7 ∣ Nat.card (centralizer ({w} : Set G)))
    (hc3 : ∀ s : G, orderOf s = 3 → IsConj z s ∨ ¬ 7 ∣ Nat.card (centralizer ({s} : Set G)))
    (h7 : 7 ∣ Nat.card (CQ z)) (h49 : ¬ 7 ^ 2 ∣ Nat.card (CQ z))
    (hq3 : ∀ q : CQ z, orderOf q = 7 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    (g : G) (ht : g0 ^ 3 ∈ zpowers g) (hodd : Odd (orderOf g))
    (hpr : ∀ q : ℕ, q.Prime → 7 < q → ¬ q ∣ orderOf g) :
    ∃ d : G, d * g * d⁻¹ ∈ zpowers g0 := by
  have ht7 : orderOf (g0 ^ 3) = 7 := by
    rw [orderOf_pow_of_dvd (x := g0) (n := 3) (by norm_num) (by rw [hg21]; norm_num), hg21]
  have hn7 : 7 ∣ orderOf g := by rw [← ht7]; exact orderOf_dvd_of_mem_zpowers ht
  have hn49 : ¬ 49 ∣ orderOf g := fun h => h49G (h.trans (orderOf_dvd_natCard g))
  have hne : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hn5 : ¬ 5 ∣ orderOf g := by
    intro h
    have hw : orderOf (g ^ (orderOf g / 5)) = 5 := orderOf_pow_orderOf_div hne h
    have hwg : g ^ (orderOf g / 5) ∈ zpowers g := (zpowers g).pow_mem (Subgroup.mem_zpowers g) _
    have := orderOf_dvd_card_centralizer (commute_of_mem_zpowers hwg ht)
    rw [ht7] at this
    exact h5 _ hw this
  have hprimes : ∀ q : ℕ, q.Prime → q ∣ orderOf g → q = 3 ∨ q = 7 := by
    intro q hq hqd
    have hq7 : q ≤ 7 := by
      by_contra hlt
      exact hpr q hq (by omega) hqd
    obtain ⟨k, hk⟩ := hodd
    have hq2 := hq.two_le
    interval_cases q
    · exfalso; obtain ⟨m, hm⟩ := hqd; omega
    · left; rfl
    · exact absurd hq (by norm_num)
    · exact absurd hqd hn5
    · exact absurd hq (by norm_num)
    · right; rfl
  obtain ⟨r, hr⟩ := hn7
  have h7r : ¬ 7 ∣ r := fun h => hn49 (by rw [hr]; obtain ⟨s, hs⟩ := h; exact ⟨s, by rw [hs]; ring⟩)
  have hrne : r ≠ 0 := by rintro rfl; exact hne (by omega)
  have hrp : ∀ {d : ℕ}, d.Prime → d ∣ r → d = 3 := by
    intro d hd hdr
    rcases hprimes d hd (by rw [hr]; exact Dvd.dvd.mul_left hdr 7) with h | h
    · exact h
    · exact absurd (h ▸ hdr) h7r
  have ht1 : g0 ^ 3 ≠ 1 := by intro h; rw [h, orderOf_one] at ht7; omega
  have ht7p : (g0 ^ 3) ^ 7 = 1 := by
    have := pow_orderOf_eq_one (g0 ^ 3); rwa [ht7] at this
  by_cases hr1 : r = 1
  · -- order 7
    subst hr1
    have hg7 : g ^ 7 = 1 := by
      have := pow_orderOf_eq_one g; rwa [hr, mul_one] at this
    have hgt : g ∈ zpowers (g0 ^ 3) :=
      mem_zpowers_of_prime_dvd (by norm_num : Nat.Prime 7) (y := g) ht (Subgroup.mem_zpowers g)
        ht7p ht1 hg7
    refine ⟨1, ?_⟩
    have : g ∈ zpowers g0 := Subgroup.zpowers_le.2 ((zpowers g0).pow_mem (Subgroup.mem_zpowers g0) 3) hgt
    simpa using this
  · -- 3 ∣ r
    have hrpow : r = 3 ^ r.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hrne hrp
    have ha : r.primeFactorsList.length ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hrpow; exact hr1 hrpow
    have h3n : 3 ∣ orderOf g := by
      rw [hr, hrpow]
      exact Dvd.dvd.mul_left (dvd_pow_self 3 ha) 7
    -- conjugate the order-3 element of `⟨g⟩` onto `z`
    set u := g ^ (orderOf g / 3) with hudef
    have hu3 : orderOf u = 3 := orderOf_pow_orderOf_div hne h3n
    have huG : u ∈ zpowers g := (zpowers g).pow_mem (Subgroup.mem_zpowers g) _
    have hconj : ∃ c : G, c * z * c⁻¹ = u := by
      rcases hc3 u hu3 with h | h
      · exact isConj_iff.1 h
      · exact absurd (by
          have := orderOf_dvd_card_centralizer (commute_of_mem_zpowers huG ht)
          rwa [ht7] at this) h
    obtain ⟨c, hc⟩ := hconj
    -- same for `g₀⁷`
    set u0 := g0 ^ 7 with hu0def
    have hu03 : orderOf u0 = 3 := by
      rw [orderOf_pow_of_dvd (x := g0) (n := 7) (by norm_num) (by rw [hg21]; norm_num), hg21]
    have hconj0 : ∃ c : G, c * z * c⁻¹ = u0 := by
      rcases hc3 u0 hu03 with h | h
      · exact isConj_iff.1 h
      · refine absurd ?_ h
        have := orderOf_dvd_card_centralizer
          (show Commute u0 (g0 ^ 3) from (Commute.refl g0).pow_pow 7 3)
        rwa [ht7] at this
    obtain ⟨c0, hc0⟩ := hconj0
    set g1 := c⁻¹ * g * c with hg1
    set g01 := c0⁻¹ * g0 * c0 with hg01
    have hg1' : g1 = c⁻¹ * g * c⁻¹⁻¹ := by rw [hg1, inv_inv]
    have hg01' : g01 = c0⁻¹ * g0 * c0⁻¹⁻¹ := by rw [hg01, inv_inv]
    have ho1 : orderOf g1 = orderOf g := by rw [hg1', orderOf_conj_eq_s7]
    have ho01 : orderOf g01 = 21 := by rw [hg01', orderOf_conj_eq_s7, hg21]
    have hz1 : z ∈ zpowers g1 := by
      have := conj_mem_zpowers huG c⁻¹
      have e : c⁻¹ * u * c⁻¹⁻¹ = z := by rw [← hc]; group
      rw [e, ← hg1'] at this
      exact this
    have hth1 : c⁻¹ * g0 ^ 3 * c ∈ zpowers g1 := by
      have := conj_mem_zpowers ht c⁻¹
      rw [← hg1'] at this
      simpa using this
    have hto1 : orderOf (c⁻¹ * g0 ^ 3 * c) = 7 := by
      have := orderOf_conj_eq_s7 c⁻¹ (g0 ^ 3)
      rw [inv_inv] at this
      rw [this, ht7]
    have hz01 : g01 ^ 7 = z := by
      rw [hg01', conj_pow, ← hu0def, ← hc0]; group
    by_cases h9 : 9 ∣ orderOf g
    · exact (k9 z hz3 hq3 hz1 hth1 hto1 (by rw [ho1]; exact h9)).elim
    · have hn21 : orderOf g = 21 := by
        have hr3 : r.primeFactorsList.length = 1 := by
          by_contra hne1
          apply h9
          rw [hr, hrpow]
          have : 2 ≤ r.primeFactorsList.length := by omega
          exact Dvd.dvd.mul_left (by
            calc 9 = 3 ^ 2 := by norm_num
              _ ∣ 3 ^ r.primeFactorsList.length := pow_dvd_pow 3 this) 7
        rw [hr, hrpow, hr3]; norm_num
      obtain ⟨M, hM⟩ := k21 z hz3 h7 h49 hz1 hth1 hto1 (by rw [ho1, hn21]) ho01 hz01
      refine ⟨c0 * M * c⁻¹, ?_⟩
      have e : c0 * M * c⁻¹ * g * (c0 * M * c⁻¹)⁻¹ = c0 * (M * g1 * M⁻¹) * c0⁻¹ := by
        rw [hg1]; group
      rw [e]
      exact conj_zpowers_back c0 hM

end CFSG.LeanEval.Ore.LyR3
