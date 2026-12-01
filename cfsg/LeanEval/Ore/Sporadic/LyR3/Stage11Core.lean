module

public import LeanEval.Ore.Sporadic.LyR3.Stage11K

/-!
# Stage 11: the generic core

`t` has order 11.  Every `g` (odd order, primes `≤ 11`) with `t ∈ ⟨g⟩` has order 11 or 33.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

theorem stage11_core {G : Type*} [Group G] [Finite G] (z t : G) (S : Set G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (ht11 : orderOf t = 11) (h121 : ¬ 121 ∣ Nat.card G)
    (h5 : ∀ w : G, orderOf w = 5 → ¬ 11 ∣ Nat.card (centralizer ({w} : Set G)))
    (h7 : ∀ u : G, orderOf u = 7 → ¬ Commute u t)
    (hc3 : ∀ s : G, orderOf s = 3 → IsConj z s ∨ ¬ 11 ∣ Nat.card (centralizer ({s} : Set G)))
    (hq3 : ∀ q : CQ z, orderOf q = 11 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    (hS11 : ∀ g : G, orderOf g = 11 → g ∈ S) (hS33 : ∀ g : G, orderOf g = 33 → g ∈ S)
    (g : G) (ht : t ∈ zpowers g) (hodd : Odd (orderOf g))
    (hpr : ∀ q : ℕ, q.Prime → 11 < q → ¬ q ∣ orderOf g) : g ∈ S := by
  have hn11 : 11 ∣ orderOf g := by rw [← ht11]; exact orderOf_dvd_of_mem_zpowers ht
  have hn121 : ¬ 121 ∣ orderOf g := fun h => h121 (h.trans (orderOf_dvd_natCard g))
  have hne : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hn7 : ¬ 7 ∣ orderOf g := by
    intro h
    have hu : orderOf (g ^ (orderOf g / 7)) = 7 := orderOf_pow_orderOf_div hne h
    have hug : g ^ (orderOf g / 7) ∈ zpowers g := (zpowers g).pow_mem (Subgroup.mem_zpowers g) _
    exact h7 _ hu (commute_of_mem_zpowers hug ht)
  have hn5 : ¬ 5 ∣ orderOf g := by
    intro h
    have hw : orderOf (g ^ (orderOf g / 5)) = 5 := orderOf_pow_orderOf_div hne h
    have hwg : g ^ (orderOf g / 5) ∈ zpowers g := (zpowers g).pow_mem (Subgroup.mem_zpowers g) _
    have := orderOf_dvd_card_centralizer (commute_of_mem_zpowers hwg ht)
    rw [ht11] at this
    exact h5 _ hw this
  have hprimes : ∀ q : ℕ, q.Prime → q ∣ orderOf g → q = 3 ∨ q = 11 := by
    intro q hq hqd
    have hq7 : q ≤ 11 := by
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
    · exact absurd hqd hn7
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · right; rfl
  obtain ⟨r, hr⟩ := hn11
  have h11r : ¬ 11 ∣ r := fun h => hn121 (by rw [hr]; obtain ⟨s, hs⟩ := h; exact ⟨s, by rw [hs]; ring⟩)
  have hrne : r ≠ 0 := by rintro rfl; exact hne (by omega)
  have hrp : ∀ {d : ℕ}, d.Prime → d ∣ r → d = 3 := by
    intro d hd hdr
    rcases hprimes d hd (by rw [hr]; exact Dvd.dvd.mul_left hdr 11) with h | h
    · exact h
    · exact absurd (h ▸ hdr) h11r
  by_cases hr1 : r = 1
  · subst hr1
    exact hS11 g (by rw [hr])
  · have hrpow : r = 3 ^ r.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hrne hrp
    have ha : r.primeFactorsList.length ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hrpow; exact hr1 hrpow
    have h3n : 3 ∣ orderOf g := by
      rw [hr, hrpow]
      exact Dvd.dvd.mul_left (dvd_pow_self 3 ha) 11
    by_cases h9 : 9 ∣ orderOf g
    · exfalso
      set u := g ^ (orderOf g / 3) with hudef
      have hu3 : orderOf u = 3 := orderOf_pow_orderOf_div hne h3n
      have huG : u ∈ zpowers g := (zpowers g).pow_mem (Subgroup.mem_zpowers g) _
      have hconj : ∃ c : G, c * z * c⁻¹ = u := by
        rcases hc3 u hu3 with h | h
        · exact isConj_iff.1 h
        · exact absurd (by
            have := orderOf_dvd_card_centralizer (commute_of_mem_zpowers huG ht)
            rwa [ht11] at this) h
      obtain ⟨c, hc⟩ := hconj
      have hg1' : c⁻¹ * g * c = c⁻¹ * g * c⁻¹⁻¹ := by rw [inv_inv]
      have ho1 : orderOf (c⁻¹ * g * c) = orderOf g := by rw [hg1', orderOf_conj_eq_s7]
      have hz1 : z ∈ zpowers (c⁻¹ * g * c) := by
        have := conj_mem_zpowers huG c⁻¹
        have e : c⁻¹ * u * c⁻¹⁻¹ = z := by rw [← hc]; group
        rw [e, ← hg1'] at this
        exact this
      have hth1 : c⁻¹ * t * c ∈ zpowers (c⁻¹ * g * c) := by
        have := conj_mem_zpowers ht c⁻¹
        rw [← hg1'] at this
        simpa using this
      have hto1 : orderOf (c⁻¹ * t * c) = 11 := by
        have := orderOf_conj_eq_s7 c⁻¹ t
        rw [inv_inv] at this
        rw [this, ht11]
      exact k9_11 z hz3 hq3 hz1 hth1 hto1 (by rw [ho1]; exact h9)
    · have hn33 : orderOf g = 33 := by
        have hr3 : r.primeFactorsList.length = 1 := by
          by_contra hne1
          apply h9
          rw [hr, hrpow]
          have : 2 ≤ r.primeFactorsList.length := by omega
          exact Dvd.dvd.mul_left (by
            calc 9 = 3 ^ 2 := by norm_num
              _ ∣ 3 ^ r.primeFactorsList.length := pow_dvd_pow 3 this) 11
        rw [hr, hrpow, hr3]; norm_num
      exact hS33 g hn33

end CFSG.LeanEval.Ore.LyR3
