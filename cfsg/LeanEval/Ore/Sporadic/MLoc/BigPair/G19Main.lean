module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19V4

/-!
# GW-light: no prime `≥ 7` in `C(y)` when involution centralisers are tiny

`no_large_prime_of_small_cent` (abstract `G`): every involution has `|C(s)| ∣ 4`, conjugate
involutions have product of order `≤ 6`, `|G|` is even.  Then `G` has no element of prime order
`q ≥ 7`.  (Sylow 2 of order `≤ 4`: cyclic ⇒ `false_of_cyclic_sylow`, Klein four ⇒
`false_of_klein_sylow`.)

`no_large_prime_in_centralizer` (ambient `M`, `y` of prime order `p ∥ |M|`, `p` odd): if every
involution `s` commuting with `y` has `|C(s) ∩ C(y)| ≤ 4p`, involutions commuting with `y` satisfy
the 2A bound, and some involution commutes with `y`, then `C(y)` has no element of prime order
`q ≥ 7`, `q ≠ p`.  For `M = Gmat`, `y = y19`: the B-bound `|C_B(19)| = 38` and
`19 ∤ |C(2B)|` give the first hypothesis.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

theorem no_large_prime_of_small_cent {G : Type} [Group G] [Finite G]
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4)
    (h2A : ∀ s t : G, orderOf s = 2 → IsConj s t → orderOf (s * t) ≤ 6)
    (h2 : 2 ∣ Nat.card G)
    {x : G} {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hx : orderOf x = q) : False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hT2 : 2 ∣ Nat.card T := by
    simpa using T.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using h2)
  -- an involution in `Z(T)`; `T ≤ C(z)`, so `|T| ∣ 4`
  haveI : Nontrivial T := by
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := T) 2 hT2
    exact ⟨⟨t, 1, fun h => by rw [h, orderOf_one] at ht; omega⟩⟩
  have hZ : Nontrivial (center T) := T.isPGroup.center_nontrivial
  have hZ2 : 2 ∣ Nat.card (center T) := by
    obtain ⟨k, hk⟩ := (T.isPGroup.to_subgroup (center T)).exists_card_eq
    rcases k with _ | k
    · rw [pow_zero] at hk
      exact absurd hk (Finite.one_lt_card_iff_nontrivial.mpr hZ).ne'
    · rw [hk, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center T) 2 hZ2
  have hz' : orderOf ((z : T) : G) = 2 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz]
  have hTle : (T : Subgroup G) ≤ centralizer {((z : T) : G)} := by
    intro t ht
    rw [mem_centralizer_singleton_iff]
    have := (mem_center_iff.mp z.2) ⟨t, ht⟩
    have h' := congrArg Subtype.val this
    simp only [Subgroup.coe_mul] at h'
    exact h'
  have hT4 : Nat.card T ∣ 4 := (Subgroup.card_dvd_of_le hTle).trans (hcent _ hz')
  by_cases hc : IsCyclic T
  · exact false_of_cyclic_sylow hcent h2A T hc h2 hq hq7 hx
  · have h4 : Nat.card T = 4 := by
      have hle := Nat.le_of_dvd (by norm_num) hT4
      have : Nat.card T ≠ 2 := fun h =>
        hc (isCyclic_of_prime_card (p := 2) h)
      have h0 : 0 < Nat.card T := Nat.card_pos
      interval_cases h : Nat.card T <;> simp_all <;> omega
    exact false_of_klein_sylow hcent T h4 hc hq hq7 hx

end CFSG.LeanEval.Ore.M.BigPair
