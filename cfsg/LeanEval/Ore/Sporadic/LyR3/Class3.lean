module

public import LeanEval.Ore.Sporadic.LyR3.W33

/-!
# Ly: consequences of the classification of the elements of order 3

`class3_J` (in `LyonsData`): every element of order 3 is conjugate to `x1J` (3A) or `x1J * x2J` (3B); it is the
corpus `LyData.lemma45_classes` (certificate 6109).  Here: centraliser orders, and no element of order a prime
`p > 11` commutes with an element of order 3 (feeds `card_t31`, `card_t37`, `card_t67`).
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup CFSG.Sporadic.Recognition.LyonsSims CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem card_cent_three {u : J} (hu : orderOf u = 3) :
    Nat.card ↥(centralizer ({u} : Set J)) = 2694384000 ∨
      Nat.card ↥(centralizer ({u} : Set J)) = 87480 ∨
      Nat.card ↥(centralizer ({u} : Set J)) = 174960 := by
  rcases class3_J u hu with h | h
  · left; rw [← card_centralizer_eq_of_isConj h]; exact card_C_x1
  · right
    rw [← card_centralizer_eq_of_isConj h]
    exact lyons_spec.2.2.2

theorem le_eleven_of_dvd {q a b c d e : ℕ} (hq : q.Prime)
    (h : q ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) : q ≤ 11 := by
  have hp : ∀ (r n : ℕ), r.Prime → q ∣ r ^ n → q ≤ r := fun r n hr hd =>
    Nat.le_of_dvd hr.pos (((Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hd)) ▸ dvd_rfl)
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
        · have := hp 2 a (by norm_num) h; omega
        · have := hp 3 b (by norm_num) h; omega
      · have := hp 5 c (by norm_num) h; omega
    · have := hp 7 d (by norm_num) h; omega
  · exact hp 11 e (by norm_num) h

/-- an element of order 3 does not commute with an element of prime order `p > 11` -/
theorem not_commute_three_prime {p : ℕ} (hp : p.Prime) (hp11 : 11 < p) {u σ : J}
    (hu : orderOf u = 3) (hσ : orderOf σ = p) : σ * u ≠ u * σ := by
  intro h
  have hmem : σ ∈ centralizer ({u} : Set J) := mem_centralizer_singleton_iff.2 h
  have hd := Subgroup.orderOf_dvd_natCard _ hmem
  rw [Subgroup.orderOf_mk, Subgroup.orderOf_coe, hσ] at hd
  have : p ≤ 11 := by
    rcases card_cent_three hu with h' | h' | h' <;> rw [h'] at hd
    · exact le_eleven_of_dvd (a := 7) (b := 7) (c := 3) (d := 1) (e := 1) hp
        (by norm_num; exact hd)
    · exact le_eleven_of_dvd (a := 3) (b := 7) (c := 1) (d := 0) (e := 0) hp
        (by norm_num; exact hd)
    · exact le_eleven_of_dvd (a := 4) (b := 7) (c := 1) (d := 0) (e := 0) hp
        (by norm_num; exact hd)
  omega

end CFSG.LeanEval.Ore.LyR3
