module

public import LeanEval.Ore.Sporadic.B.Primes.Invol

/-!
# B-P, `p = 47`: the covering piece

The covering lemma `B47_cover` for elements of order 47.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

/-- `47` divides none of the four involution-centraliser orders. -/
theorem not_dvd_babyCentOrder_47 : ∀ k : Fin 4, ¬ 47 ∣ babyCentOrder k := by
  intro k; fin_cases k <;> norm_num [babyCentOrder]

/-- Elements `g` of `C(t)` (with `t` of order 47) whose cyclic group contains `t` lie in `⟨t⟩`. -/
theorem B47_hodd {t : B} (ht : orderOf t = 47) {g : B} (hgt : g ∈ Subgroup.centralizer {t})
    (hg : t ∈ Subgroup.zpowers g)
    (hodd : ∀ q, q.Prime → q ≠ 2 → q < 47 → ¬ q ∣ orderOf g) : g ∈ Subgroup.zpowers t :=
  mem_zpowers_of_top (p := 47) (by norm_num) (by rw [card_B]; decide +kernel)
    (fun q hq hd => by rcases prime_dvd_card_B hq hd with h | h | h | h | h | h | h | h | h | h | h <;>
      omega)
    ht (fun _ hz hc => B_no_invol_commutes (p := 47) (by norm_num) not_dvd_babyCentOrder_47 ht hz hc)
    (Subgroup.mem_centralizer_singleton_iff.1 hgt) hg hodd

/-- Piece B-P, `p = 47`: hypothesis 2 of the priority covering lemma `L0′` for `T 47 = {t, t⁻¹}`,
given an element `t` of order 47 and `x` with `x t x⁻¹ = t ^ 2`. -/
theorem B47_cover (t x : B) (ht : orderOf t = 47) (hx : x * t * x⁻¹ = t ^ 2) :
    (∀ s : B, orderOf s = 47 → ∃ t' ∈ ({t, t⁻¹} : Set B), IsConj t' s) ∧
    ∀ t' ∈ ({t, t⁻¹} : Set B), ∀ g ∈ Subgroup.centralizer {t'}, t' ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 47 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hnd : ¬ 47 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel
  have hdvd : 47 ∣ Nat.card B := by rw [card_B]; decide +kernel
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem (p := 47) (by norm_num) hdvd hnd ht hx [1, 46]
      (by decide) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨t, by simp, by simpa using hc⟩
    · refine ⟨t⁻¹, by simp, ?_⟩
      have : t ^ 46 = t⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 46 + 1 = orderOf t by omega, pow_orderOf_eq_one]
      rwa [this] at hc
  · intro t' ht' g hgt hg hodd
    have hxt' : x * t' * x⁻¹ = t' ^ 2 ∧ orderOf t' = 47 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl
      · exact ⟨hx, ht⟩
      · exact ⟨conj_inv_pow hx, by rw [orderOf_inv]; exact ht⟩
    exact zpowers_subset_commutatorSet (p := 47) (by norm_num) hxt'.2 hxt'.1 (by norm_num)
      (B47_hodd hxt'.2 hgt hg hodd)

end CFSG.LeanEval.Ore
