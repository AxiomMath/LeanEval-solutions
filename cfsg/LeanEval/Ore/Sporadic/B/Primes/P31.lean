module

public import LeanEval.Ore.Sporadic.B.Primes.P47Exact

/-!
# B-P, `p = 31`: the covering piece

The covering lemma `B31_cover` for elements of order 31.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

/-- `31` divides none of the four involution-centraliser orders. -/
theorem not_dvd_babyCentOrder_31 : ∀ k : Fin 4, ¬ 31 ∣ babyCentOrder k := by
  intro k; fin_cases k <;> norm_num [babyCentOrder]

/-- Piece B-P, `p = 31`: hypothesis 2 of `L0′` for `T 31 = {t, t⁻¹}` given `t` of order 31 with
`x t x⁻¹ = t ^ 9` (9 has order 15 mod 31, `31A/B`), and the 47-witness `(t47, x47)` which gives
`|C(47)| = 47` (hence no element of order 47 commutes with `t`). -/
theorem B31_cover (t x t47 x47 : B) (ht : orderOf t = 31) (hx : x * t * x⁻¹ = t ^ 9)
    (h47 : orderOf t47 = 47) (hx47 : x47 * t47 * x47⁻¹ = t47 ^ 2) :
    (∀ s : B, orderOf s = 31 → ∃ t' ∈ ({t, t⁻¹} : Set B), IsConj t' s) ∧
    ∀ t' ∈ ({t, t⁻¹} : Set B), ∀ g ∈ Subgroup.centralizer {t'}, t' ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 31 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hnd : ¬ 31 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel
  have hdvd : 31 ∣ Nat.card B := by rw [card_B]; decide +kernel
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem (p := 31) (by norm_num) hdvd hnd ht hx [1, 30]
      (by decide) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨t, by simp, by simpa using hc⟩
    · refine ⟨t⁻¹, by simp, ?_⟩
      have : t ^ 30 = t⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 30 + 1 = orderOf t by omega, pow_orderOf_eq_one]
      rwa [this] at hc
  · intro t' ht' g hgt hg hodd
    have hxt' : x * t' * x⁻¹ = t' ^ 9 ∧ orderOf t' = 31 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl
      · exact ⟨hx, ht⟩
      · exact ⟨conj_inv_pow hx, by rw [orderOf_inv]; exact ht⟩
    have hbig : ∀ q, q.Prime → 31 < q → ¬ q ∣ orderOf g := by
      intro q hq hq31 hqd
      have hqB : q ∣ Nat.card B := hqd.trans (orderOf_dvd_natCard g)
      have hq47 : q = 47 := by
        rcases prime_dvd_card_B hq hqB with h | h | h | h | h | h | h | h | h | h | h <;> omega
      subst hq47
      obtain ⟨u, huo, hut⟩ := exists_prime_order_commute hq hqd
        (Subgroup.mem_centralizer_singleton_iff.1 hgt)
      have hC := B47_card_centralizer_all t47 x47 h47 hx47 huo
      have := orderOf_dvd_of_commute_card hut hC
      rw [hxt'.2] at this
      omega
    have hz := mem_zpowers_of_primes (p := 31) (by norm_num) hnd hxt'.2
      (fun _ hz hc => B_no_invol_commutes (p := 31) (by norm_num) not_dvd_babyCentOrder_31 hxt'.2 hz hc)
      (Subgroup.mem_centralizer_singleton_iff.1 hgt) hg hodd hbig
    exact zpowers_subset_commutatorSet (p := 31) (by norm_num) hxt'.2 hxt'.1 (by norm_num) hz

end CFSG.LeanEval.Ore
