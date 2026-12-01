module

public import LeanEval.Ore.Sporadic.Local.Cyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# J4: `C(z) = ⟨z⟩` for `z` of order 29, 31, 37, 43, from small-prime data

Abstract (no model of J4): `G` any finite group of order `|J4|`. Inputs:
* `hsmall`: for every `u` of prime order `q ∈ {2, 3, 5, 11}`, `|C_G(u)|` is coprime to
  `29·31·37·43` (2A, 2B, 3A, 5A, 11A, 11B; primes 7 and 23 need not be excluded, the Sylow
  arithmetic absorbs them);
* one normaliser witness per prime: `x z x⁻¹ = z ^ k` with `k` of order `28, 10, 12, 14` mod `p`
  (`N(29) = 29:28`, `N(31) = 31:10`, `N(37) = 37:12`, `N(43) = 43:14`).
Order of the argument: 29 (support in `{7, 23, 29, 31, 37, 43}`), then 31 (excluding 29 via
`|C(29)| = 29`), 37 (excluding 29, 31) and 43 (excluding 29, 31, 37).
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup

/-- `|J4| = 2^21·3^3·5·7·11^3·23·29·31·37·43`. -/
abbrev nJ4 : ℕ := 86775571046077562880

theorem j4_big_centralizers {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nJ4)
    (hsmall : ∀ u z : G, (orderOf z = 29 ∨ orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 43) →
      (orderOf u).Prime → orderOf u ≠ 7 → orderOf u ≠ 23 → orderOf u ≠ 29 →
      orderOf u ≠ 31 → orderOf u ≠ 37 → orderOf u ≠ 43 → ¬ Commute u z)
    {z29 x29 z31 x31 z37 x37 z43 x43 : G} {k29 k31 k37 k43 : ℕ}
    (h29 : orderOf z29 = 29) (hx29 : x29 * z29 * x29⁻¹ = z29 ^ k29)
    (hk29 : 28 ∣ orderOf (k29 : ZMod 29))
    (h31 : orderOf z31 = 31) (hx31 : x31 * z31 * x31⁻¹ = z31 ^ k31)
    (hk31 : 10 ∣ orderOf (k31 : ZMod 31))
    (h37 : orderOf z37 = 37) (hx37 : x37 * z37 * x37⁻¹ = z37 ^ k37)
    (hk37 : 12 ∣ orderOf (k37 : ZMod 37))
    (h43 : orderOf z43 = 43) (hx43 : x43 * z43 * x43⁻¹ = z43 ^ k43)
    (hk43 : 14 ∣ orderOf (k43 : ZMod 43)) :
    ∀ u : G, (orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43) →
      Nat.card (centralizer ({u} : Set G)) = orderOf u := by
  -- an element of prime order commuting with a big-prime element has big-prime order
  have big : ∀ {z u : G}, (orderOf z = 29 ∨ orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 43) →
      (orderOf u).Prime → Commute u z → orderOf u = 7 ∨ orderOf u = 23 ∨ orderOf u = 29 ∨
        orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43 := by
    intro z u hz hu hc
    by_contra hne
    simp only [not_or] at hne
    exact hsmall u z hz hu hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hc
  have hl : ∀ (l : List (ℕ × ℕ)), (∀ qa ∈ l, qa.1 = 7 ∨ qa.1 = 23 ∨ qa.1 = 29 ∨ qa.1 = 31 ∨
      qa.1 = 37 ∨ qa.1 = 43) → ∀ qa ∈ l, qa.1.Prime := by
    intro l h qa hqa
    rcases h qa hqa with e | e | e | e | e | e <;> rw [e] <;> norm_num
  have c29 : Nat.card (centralizer ({z29} : Set G)) = 29 := by
    refine card_centralizer_eq_of_arith (by norm_num) h29 hG (by decide +kernel) hx29 hk29
      [(29, 1), (7, 1), (23, 1), (31, 1), (37, 1), (43, 1)] (hl _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inl h29) hu hc with e | e | e | e | e | e <;> rw [e] <;>
      decide +kernel
  -- `u` of order `q` commuting with `z` of order `p`: `p ∣ |C(u)| = |C(z_q)|`
  have excl : ∀ {z u w : G} {p q : ℕ}, q.Prime → ¬ q ^ 2 ∣ nJ4 → orderOf z = p →
      orderOf w = q → orderOf u = q → Nat.card (centralizer ({w} : Set G)) = q → Commute u z →
      p ∣ q := by
    intro z u w p q hq hnd hz hw hu hcw hc
    have hd := hz ▸ orderOf_dvd_card_centralizer_of_commute hc
    rwa [card_centralizer_eq_of_orderOf_eq hq (hG ▸ hnd) hw hu, hcw] at hd
  have c31 : Nat.card (centralizer ({z31} : Set G)) = 31 := by
    refine card_centralizer_eq_of_arith (by norm_num) h31 hG (by decide +kernel) hx31 hk31
      [(31, 1), (7, 1), (23, 1), (37, 1), (43, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inl h31)) hu hc with e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h31 h29 e c29 hc) (by norm_num)
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
  have c37 : Nat.card (centralizer ({z37} : Set G)) = 37 := by
    refine card_centralizer_eq_of_arith (by norm_num) h37 hG (by decide +kernel) hx37 hk37
      [(37, 1), (7, 1), (23, 1), (43, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inr (Or.inl h37))) hu hc with e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h37 h29 e c29 hc) (by norm_num)
    · exact absurd (excl (by norm_num) (by decide +kernel) h37 h31 e c31 hc) (by norm_num)
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
  have c43 : Nat.card (centralizer ({z43} : Set G)) = 43 := by
    refine card_centralizer_eq_of_arith (by norm_num) h43 hG (by decide +kernel) hx43 hk43
      [(43, 1), (7, 1), (23, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inr (Or.inr h43))) hu hc with e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h43 h29 e c29 hc) (by norm_num)
    · exact absurd (excl (by norm_num) (by decide +kernel) h43 h31 e c31 hc) (by norm_num)
    · exact absurd (excl (by norm_num) (by decide +kernel) h43 h37 e c37 hc) (by norm_num)
    · rw [e]; decide +kernel
  intro u hu
  rcases hu with e | e | e | e <;> rw [e]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h29 e, c29]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h31 e, c31]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h37 e, c37]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h43 e, c43]

/-- Class-level form: `|C_G(u)|` coprime to `29·31·37·43` for `u` of prime order `2, 3, 5, 11`. -/
theorem j4_big_centralizers_of_coprime {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nJ4)
    (hsmall : ∀ u : G, (orderOf u).Prime → orderOf u ≠ 7 → orderOf u ≠ 23 → orderOf u ≠ 29 →
      orderOf u ≠ 31 → orderOf u ≠ 37 → orderOf u ≠ 43 →
      Nat.Coprime (29 * 31 * 37 * 43) (Nat.card (centralizer ({u} : Set G))))
    {z29 x29 z31 x31 z37 x37 z43 x43 : G} {k29 k31 k37 k43 : ℕ}
    (h29 : orderOf z29 = 29) (hx29 : x29 * z29 * x29⁻¹ = z29 ^ k29)
    (hk29 : 28 ∣ orderOf (k29 : ZMod 29))
    (h31 : orderOf z31 = 31) (hx31 : x31 * z31 * x31⁻¹ = z31 ^ k31)
    (hk31 : 10 ∣ orderOf (k31 : ZMod 31))
    (h37 : orderOf z37 = 37) (hx37 : x37 * z37 * x37⁻¹ = z37 ^ k37)
    (hk37 : 12 ∣ orderOf (k37 : ZMod 37))
    (h43 : orderOf z43 = 43) (hx43 : x43 * z43 * x43⁻¹ = z43 ^ k43)
    (hk43 : 14 ∣ orderOf (k43 : ZMod 43)) :
    ∀ u : G, (orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43) →
      Nat.card (centralizer ({u} : Set G)) = orderOf u := by
  refine j4_big_centralizers hG ?_ h29 hx29 hk29 h31 hx31 hk31 h37 hx37 hk37 h43 hx43 hk43
  intro u z hz hu h7 h23 h29' h31' h37' h43' hc
  have hcop := hsmall u hu h7 h23 h29' h31' h37' h43'
  have hd := orderOf_dvd_card_centralizer_of_commute hc
  have hp : orderOf z ∣ 29 * 31 * 37 * 43 := by
    rcases hz with e | e | e | e <;> rw [e] <;> norm_num
  have h1 := Nat.dvd_gcd hp hd
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h1
  subst h1
  rcases hz with e | e | e | e <;> simp at e

end CFSG.LeanEval.Ore.Cyclic

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup

/-- Variant needing no exclusion of 7, 11, 23: only 2, 3, 5 (`hsmall`) and three big-prime pairs
(29–31, 29–37, 43–37; from fixed spaces on the 112-dim module, `J4Fix`). Order of the argument:
29 (support `{7, 11³, 23, 29, 43}`), 37 (`{7, 11³, 23, 31, 37}`), 43 (`{7, 11³, 23, 31, 43}`),
31 (`{7, 11³, 23, 31}`). -/
theorem j4_big_centralizers2 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nJ4)
    (hsmall : ∀ u z : G, (orderOf z = 29 ∨ orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 43) →
      (orderOf u).Prime → orderOf u ≠ 7 → orderOf u ≠ 11 → orderOf u ≠ 23 → orderOf u ≠ 29 →
      orderOf u ≠ 31 → orderOf u ≠ 37 → orderOf u ≠ 43 → ¬ Commute u z)
    (h2931 : ∀ u z : G, orderOf z = 29 → orderOf u = 31 → ¬ Commute u z)
    (h2937 : ∀ u z : G, orderOf z = 29 → orderOf u = 37 → ¬ Commute u z)
    (h4337 : ∀ u z : G, orderOf z = 43 → orderOf u = 37 → ¬ Commute u z)
    {z29 x29 z31 x31 z37 x37 z43 x43 : G} {k29 k31 k37 k43 : ℕ}
    (h29 : orderOf z29 = 29) (hx29 : x29 * z29 * x29⁻¹ = z29 ^ k29)
    (hk29 : 28 ∣ orderOf (k29 : ZMod 29))
    (h31 : orderOf z31 = 31) (hx31 : x31 * z31 * x31⁻¹ = z31 ^ k31)
    (hk31 : 10 ∣ orderOf (k31 : ZMod 31))
    (h37 : orderOf z37 = 37) (hx37 : x37 * z37 * x37⁻¹ = z37 ^ k37)
    (hk37 : 12 ∣ orderOf (k37 : ZMod 37))
    (h43 : orderOf z43 = 43) (hx43 : x43 * z43 * x43⁻¹ = z43 ^ k43)
    (hk43 : 14 ∣ orderOf (k43 : ZMod 43)) :
    ∀ u : G, (orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43) →
      Nat.card (centralizer ({u} : Set G)) = orderOf u := by
  have big : ∀ {z u : G}, (orderOf z = 29 ∨ orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 43) →
      (orderOf u).Prime → Commute u z → orderOf u = 7 ∨ orderOf u = 11 ∨ orderOf u = 23 ∨
        orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43 := by
    intro z u hz hu hc
    by_contra hne
    simp only [not_or] at hne
    exact hsmall u z hz hu hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1
      hne.2.2.2.2.2.2 hc
  have hl : ∀ (l : List (ℕ × ℕ)), (∀ qa ∈ l, qa.1 = 7 ∨ qa.1 = 11 ∨ qa.1 = 23 ∨ qa.1 = 29 ∨
      qa.1 = 31 ∨ qa.1 = 37 ∨ qa.1 = 43) → ∀ qa ∈ l, qa.1.Prime := by
    intro l h qa hqa
    rcases h qa hqa with e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  have excl : ∀ {z u w : G} {p q : ℕ}, q.Prime → ¬ q ^ 2 ∣ nJ4 → orderOf z = p →
      orderOf w = q → orderOf u = q → Nat.card (centralizer ({w} : Set G)) = q → Commute u z →
      p ∣ q := by
    intro z u w p q hq hnd hz hw hu hcw hc
    have hd := hz ▸ orderOf_dvd_card_centralizer_of_commute hc
    rwa [card_centralizer_eq_of_orderOf_eq hq (hG ▸ hnd) hw hu, hcw] at hd
  have c29 : Nat.card (centralizer ({z29} : Set G)) = 29 := by
    refine card_centralizer_eq_of_arith (by norm_num) h29 hG (by decide +kernel) hx29 hk29
      [(29, 1), (7, 1), (11, 3), (23, 1), (43, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inl h29) hu hc with e | e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd hc (h2931 u z29 h29 e)
    · exact absurd hc (h2937 u z29 h29 e)
    · rw [e]; decide +kernel
  have c37 : Nat.card (centralizer ({z37} : Set G)) = 37 := by
    refine card_centralizer_eq_of_arith (by norm_num) h37 hG (by decide +kernel) hx37 hk37
      [(37, 1), (7, 1), (11, 3), (23, 1), (31, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inr (Or.inl h37))) hu hc with e | e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h37 h29 e c29 hc) (by norm_num)
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd hc.symm (h4337 z37 u e h37)
  have c43 : Nat.card (centralizer ({z43} : Set G)) = 43 := by
    refine card_centralizer_eq_of_arith (by norm_num) h43 hG (by decide +kernel) hx43 hk43
      [(43, 1), (7, 1), (11, 3), (23, 1), (31, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inr (Or.inr h43))) hu hc with e | e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h43 h29 e c29 hc) (by norm_num)
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h43 h37 e c37 hc) (by norm_num)
    · rw [e]; decide +kernel
  have c31 : Nat.card (centralizer ({z31} : Set G)) = 31 := by
    refine card_centralizer_eq_of_arith (by norm_num) h31 hG (by decide +kernel) hx31 hk31
      [(31, 1), (7, 1), (11, 3), (23, 1)] (hl _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases big (Or.inr (Or.inl h31)) hu hc with e | e | e | e | e | e | e
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h31 h29 e c29 hc) (by norm_num)
    · rw [e]; decide +kernel
    · exact absurd (excl (by norm_num) (by decide +kernel) h31 h37 e c37 hc) (by norm_num)
    · exact absurd (excl (by norm_num) (by decide +kernel) h31 h43 e c43 hc) (by norm_num)
  intro u hu
  rcases hu with e | e | e | e <;> rw [e]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h29 e, c29]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h31 e, c31]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h37 e, c37]
  · rw [card_centralizer_eq_of_orderOf_eq (by norm_num) (hG ▸ by decide +kernel) h43 e, c43]

end CFSG.LeanEval.Ore.Cyclic
