module

public import LeanEval.Ore.Sporadic.Local.Cyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Th 19A and B 13A, 17A, 19A, 23A: what the Sylow arithmetic needs

Abstract (no group model): `G` any finite group of order `|Th|` resp. `|B|`.

* Th: `|C(19A)| = 19` from a normaliser witness of order 18 mod 19 (`N(19) = 19:18`) and EITHER
  (A) no element of order 2, 3, 5 commutes with `z` (7, 13, 31 are absorbed by the arithmetic), OR
  (B) no element of order 2, 5, 7, 13, 31 commutes with `z` (3 is absorbed).
* B: with a normaliser witness and the true prime support, the Sylow arithmetic leaves a gap in the
  `q`-parts: `|C(17A)| ≤ 68` once `2 ^ 10 ∤ |C(17A)|`, `|C(19A)| ≤ 38` once `2 ^ 19 ∤`,
  `|C(23A)| ≤ 46` once `2 ^ 11 ∤`, `|C(13A)| ≤ 312` once `2 ^ 7 ∤` and `3 ^ 4 ∤`.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup

/-- `|Th| = 2^15·3^10·5^3·7^2·13·19·31`. -/
abbrev nTh : ℕ := 90745943887872000

/-- `|B| = 2^41·3^13·5^6·7^2·11·13·17·19·23·31·47`. -/
abbrev nB : ℕ := 4154781481226426191177580544000000

theorem th_card_centralizer_19 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nTh)
    {z x : G} {k : ℕ} (hz : orderOf z = 19) (hx : x * z * x⁻¹ = z ^ k)
    (hk : 18 ∣ orderOf (k : ZMod 19))
    (hsmall : (∀ u : G, orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5 → ¬ Commute u z) ∨
      (∀ u : G, orderOf u = 2 ∨ orderOf u = 5 ∨ orderOf u = 7 ∨ orderOf u = 13 ∨
        orderOf u = 31 → ¬ Commute u z)) :
    Nat.card (centralizer ({z} : Set G)) = 19 := by
  -- the primes dividing `|Th|`
  have hpr : ∀ u : G, (orderOf u).Prime → orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5 ∨
      orderOf u = 7 ∨ orderOf u = 13 ∨ orderOf u = 19 ∨ orderOf u = 31 := by
    intro u hu
    have hd : orderOf u ∣ nTh := hG ▸ orderOf_dvd_natCard u
    have : orderOf u ∣ 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31 := hd
    simp only [hu.dvd_mul, Nat.prime_dvd_prime_iff_eq hu (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hu (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hu (by norm_num : Nat.Prime 31)] at this
    rcases this with (((((h | h) | h) | h) | h) | h) | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (hu.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_three).1 (hu.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_five).1
        (hu.dvd_of_dvd_pow h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1
        (hu.dvd_of_dvd_pow h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  rcases hsmall with hA | hB
  · refine card_centralizer_eq_of_arith (by norm_num) hz hG (by decide +kernel) hx hk
      [(19, 1), (7, 2), (13, 1), (31, 1)]
      (by intro qa h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases hpr u hu with e | e | e | e | e | e | e
    · exact absurd hc (hA u (Or.inl e))
    · exact absurd hc (hA u (Or.inr (Or.inl e)))
    · exact absurd hc (hA u (Or.inr (Or.inr e)))
    all_goals (rw [e]; decide +kernel)
  · refine card_centralizer_eq_of_arith (by norm_num) hz hG (by decide +kernel) hx hk
      [(19, 1), (3, 10)] (by intro qa h; simp at h; rcases h with rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro u hu hc
    rcases hpr u hu with e | e | e | e | e | e | e
    · exact absurd hc (hB u (Or.inl e))
    · rw [e]; decide +kernel
    · exact absurd hc (hB u (Or.inr (Or.inl e)))
    · exact absurd hc (hB u (Or.inr (Or.inr (Or.inl e))))
    · exact absurd hc (hB u (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · rw [e]; decide +kernel
    · exact absurd hc (hB u (Or.inr (Or.inr (Or.inr (Or.inr e)))))

/-- B, `p ∈ {13, 17, 19, 23}`: prime support `{p} ∪ {q₁, …}` and `q`-part bounds give the exact
centraliser order. Stated for a list `l` of prime powers (the `q`-part caps). -/
theorem b_card_centralizer_le {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nB)
    {p e0 c : ℕ} (l : List (ℕ × ℕ))
    (hcase : (p = 13 ∧ e0 = 12 ∧ c = 312 ∧ l = [(13, 1), (2, 6), (3, 3)]) ∨
      (p = 17 ∧ e0 = 16 ∧ c = 68 ∧ l = [(17, 1), (2, 9)]) ∨
      (p = 19 ∧ e0 = 18 ∧ c = 38 ∧ l = [(19, 1), (2, 18)]) ∨
      (p = 23 ∧ e0 = 11 ∧ c = 46 ∧ l = [(23, 1), (2, 10)]))
    {z x : G} {k : ℕ} (hz : orderOf z = p) (hx : x * z * x⁻¹ = z ^ k)
    (hk : e0 ∣ orderOf (k : ZMod p))
    (hsupp : ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set G)) → ∃ a, (q, a) ∈ l)
    (hpart : ∀ qa ∈ l, ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set G))) :
    Nat.card (centralizer ({z} : Set G)) ≤ c := by
  have hl : ∀ qa ∈ l, qa.1.Prime := by
    rcases hcase with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      intro qa h <;> simp at h <;> rcases h with rfl | rfl | rfl <;> norm_num
  have hdvd := dvd_ppProd_of_parts Nat.card_pos.ne' l hl hsupp hpart
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  · exact card_centralizer_le_of_arith_dvd (by norm_num) hz hG (by decide +kernel) hx hk _ hl hdvd
      (by decide +kernel)
  · exact card_centralizer_le_of_arith_dvd (by norm_num) hz hG (by decide +kernel) hx hk _ hl hdvd
      (by decide +kernel)
  · exact card_centralizer_le_of_arith_dvd (by norm_num) hz hG (by decide +kernel) hx hk _ hl hdvd
      (by decide +kernel)
  · exact card_centralizer_le_of_arith_dvd (by norm_num) hz hG (by decide +kernel) hx hk _ hl hdvd
      (by decide +kernel)

end CFSG.LeanEval.Ore.Cyclic
