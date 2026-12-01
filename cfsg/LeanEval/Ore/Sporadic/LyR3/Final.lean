module

public import LeanEval.Ore.Sporadic.LyR3.Main
public import LeanEval.Ore.Sporadic.Local.CoverEven
public import CFSG.Sporadic.Schreier.LyR3EFusion

/-!
# Lyons group: the priority covering assembled
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem hT_prime {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card J) (hnd : ¬ p ^ 2 ∣ Nat.card J)
    {t : J} (ho : orderOf t = p) {s : J} (hs : orderOf s = p) :
    ∃ k, 0 < k ∧ k < p ∧ IsConj (t ^ k) s := by
  obtain ⟨x, k, hk0, hkp, hx⟩ := exists_conj_eq_pow hp hdvd hnd ho hs
  refine ⟨k, hk0, hkp, isConj_iff.2 ⟨x⁻¹, ?_⟩⟩
  rw [← hx]; group

theorem hT : ∀ p, p.Prime → p ≠ 2 → ∀ s : J, orderOf s = p → ∃ t ∈ T p, IsConj t s := by
  intro p hp hp2 s hs
  have hdvd : p ∣ Nat.card J := hs ▸ orderOf_dvd_natCard s
  have hnd : ∀ q : ℕ, q ∈ [7, 11, 31, 37, 67] → ¬ q ^ 2 ∣ Nat.card J := by
    intro q hq
    rw [card_J]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rcases prime_dvd_card hp hdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hp2
  · rcases class3 s hs with h | h
    · exact ⟨t3A, by simp [T], h⟩
    · exact ⟨t3B, by simp [T], h⟩
  · obtain ⟨g, r, hr, e, he1, he4, hg⟩ := CFSG.RankThree.PartOne.LyFive.lyFive_cover_J s hs
    have hc : IsConj (r ^ e) s := isConj_iff.2 ⟨g⁻¹, by rw [← hg]; group⟩
    rcases hr with rfl | hr
    · exact ⟨t5A ^ e, by simp [T]; exact ⟨e, by omega, by omega, Or.inl rfl⟩, hc⟩
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨t5B ^ e, by simp [T]; exact ⟨e, by omega, by omega, Or.inr rfl⟩, hc⟩
  · obtain ⟨k, h0, hk, h⟩ := hT_prime hp hdvd (hnd 7 (by simp)) order_t7 hs
    exact ⟨t7 ^ k, by simp [T]; exact ⟨k, h0, hk, rfl⟩, h⟩
  · obtain ⟨k, h0, hk, h⟩ := hT_prime hp hdvd (hnd 11 (by simp)) order_t11 hs
    exact ⟨t11 ^ k, by simp [T]; exact ⟨k, h0, hk, rfl⟩, h⟩
  · obtain ⟨k, h0, hk, h⟩ := hT_prime hp hdvd (hnd 31 (by simp)) order_t31 hs
    exact ⟨t31 ^ k, by simp [T]; exact ⟨k, h0, hk, rfl⟩, h⟩
  · obtain ⟨k, h0, hk, h⟩ := hT_prime hp hdvd (hnd 37 (by simp)) order_t37 hs
    exact ⟨t37 ^ k, by simp [T]; exact ⟨k, h0, hk, rfl⟩, h⟩
  · obtain ⟨k, h0, hk, h⟩ := hT_prime hp hdvd (hnd 67 (by simp)) order_t67 hs
    exact ⟨t67 ^ k, by simp [T]; exact ⟨k, h0, hk, rfl⟩, h⟩

theorem hodd : ∀ p, p.Prime → p ≠ 2 → ∀ t ∈ T p, orderOf t = p →
    ∀ g ∈ Subgroup.centralizer {t}, t ∈ Subgroup.zpowers g → Odd (orderOf g) →
      (∀ q, q.Prime → p < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro p hp hp2 t ht hto g hg hmem hodd hsmall
  by_cases h3 : p = 3
  · subst h3
    simp only [T, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact stage3A g hg hmem hodd hsmall
    · exact stage3B g hg hmem hodd hsmall
  by_cases h5 : p = 5
  · subst h5
    simp only [T, show (5 : ℕ) ≠ 3 by norm_num, if_false, if_true, Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl | rfl⟩ := ht
    · exact stage_pow hp order_t5A stage5A h0 hk g hg hmem hodd hsmall
    · exact stage_pow hp order_t5B stage5B h0 hk g hg hmem hodd hsmall
  by_cases h7 : p = 7
  · subst h7
    simp only [T, show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 5 by norm_num, if_false, if_true,
      Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl⟩ := ht
    exact stage_pow hp order_t7 stage7 h0 hk g hg hmem hodd hsmall
  by_cases h11 : p = 11
  · subst h11
    simp only [T, show (11 : ℕ) ≠ 3 by norm_num, show (11 : ℕ) ≠ 5 by norm_num,
      show (11 : ℕ) ≠ 7 by norm_num, if_false, if_true, Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl⟩ := ht
    exact stage_pow hp order_t11 stage11 h0 hk g hg hmem hodd hsmall
  by_cases h31 : p = 31
  · subst h31
    simp only [T, show (31 : ℕ) ≠ 3 by norm_num, show (31 : ℕ) ≠ 5 by norm_num,
      show (31 : ℕ) ≠ 7 by norm_num, show (31 : ℕ) ≠ 11 by norm_num, if_false, if_true,
      Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl⟩ := ht
    exact stage_pow hp order_t31 stage31 h0 hk g hg hmem hodd hsmall
  by_cases h37 : p = 37
  · subst h37
    simp only [T, show (37 : ℕ) ≠ 3 by norm_num, show (37 : ℕ) ≠ 5 by norm_num,
      show (37 : ℕ) ≠ 7 by norm_num, show (37 : ℕ) ≠ 11 by norm_num,
      show (37 : ℕ) ≠ 31 by norm_num, if_false, if_true, Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl⟩ := ht
    exact stage_pow hp order_t37 stage37 h0 hk g hg hmem hodd hsmall
  by_cases h67 : p = 67
  · subst h67
    simp only [T, show (67 : ℕ) ≠ 3 by norm_num, show (67 : ℕ) ≠ 5 by norm_num,
      show (67 : ℕ) ≠ 7 by norm_num, show (67 : ℕ) ≠ 11 by norm_num,
      show (67 : ℕ) ≠ 31 by norm_num, show (67 : ℕ) ≠ 37 by norm_num, if_false, if_true,
      Set.mem_setOf_eq] at ht
    obtain ⟨k, h0, hk, rfl⟩ := ht
    exact stage_pow hp order_t67 stage67 h0 hk g hg hmem hodd hsmall
  · simp [T, h3, h5, h7, h11, h31, h37, h67] at ht

theorem hone_lyz : ∀ u : J, orderOf u = 2 → IsConj lyz u := by
  intro u hu
  obtain ⟨x, hx⟩ := (CFSG.Sporadic.LySchreier.involution_centralizer_fusion_generator).2 u hu
  exact isConj_iff.2 ⟨x, hx⟩

theorem commutatorSet_J : commutatorSet J = Set.univ :=
  commutatorSet_eq_univ_of_even_first lyz orderOf_lyz hone_lyz heven T hT hodd

end CFSG.LeanEval.Ore.LyR3
