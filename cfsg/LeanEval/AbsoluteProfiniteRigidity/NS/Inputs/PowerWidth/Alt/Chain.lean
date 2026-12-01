module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Alt.Model

/-! # Even involutions are products of four `q`-th powers (helper for node `pw-alt`) -/

public section

namespace NikolovSegal.PowerWidth

open Equiv Equiv.Perm

theorem exists_even_cover {ι : Type*} [DecidableEq ι] (U : Finset ι) (hU : 2 ≤ U.card) :
    ∃ S T : Finset ι, Even S.card ∧ Even T.card ∧ S ∪ T = U := by
  rcases Nat.even_or_odd U.card with he | ho
  · exact ⟨U, ∅, he, by simp, by simp⟩
  · obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem hu
    obtain ⟨v, hv⟩ : (U.erase u).Nonempty := Finset.card_pos.1 (by omega)
    have hvu : v ≠ u := Finset.ne_of_mem_erase hv
    refine ⟨U.erase u, {u, v}, ?_, ?_, ?_⟩
    · rw [h1]; obtain ⟨j, hj⟩ := ho; exact ⟨j, by omega⟩
    · rw [Finset.card_pair hvu.symm]; exact ⟨1, rfl⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hx⟩ | rfl | rfl)
        · exact hx
        · exact hu
        · exact Finset.mem_of_mem_erase hv
      · intro hx
        by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inl ⟨hxu, hx⟩

theorem exists_klein_function (s m : ℕ) [NeZero s] (hm : 2 ≤ m) (hms : m ≤ s) :
    ∃ a : ZMod s → Kl, ∑ i, a i = 0 ∧ (Finset.univ.filter fun i => a i ≠ 0).card = m := by
  classical
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod s)))
    (n := m) (by simpa using hms)
  obtain ⟨S, T, hS, hT, hST⟩ := exists_even_cover U (by omega)
  refine ⟨fun i => ((if i ∈ S then 1 else 0), (if i ∈ T then 1 else 0)), ?_, ?_⟩
  · ext
    · simp [Prod.fst_sum, Finset.sum_boole, (ZMod.natCast_eq_zero_iff_even).2 hS]
    · simp [Prod.snd_sum, Finset.sum_boole, (ZMod.natCast_eq_zero_iff_even).2 hT]
  · rw [← hU, ← hST]
    congr 1
    ext i
    simp [Prod.ext_iff]
    tauto

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_odd_coprime (q N : ℕ) (hq : 0 < q) :
    ∃ s : ℕ, Odd s ∧ Nat.Coprime s q ∧ N ≤ s ∧ s ≤ N + 2 * q + 1 := by
  refine ⟨2 * q * (N / (2 * q) + 1) + 1, ⟨q * (N / (2 * q) + 1), by ring⟩, ?_, ?_, ?_⟩
  · have : 2 * q * (N / (2 * q) + 1) + 1 = q * (2 * (N / (2 * q) + 1)) + 1 := by ring
    rw [this]
    simp
  · have := Nat.lt_mul_div_succ N (show 0 < 2 * q by omega)
    omega
  · have := Nat.mul_div_le N (2 * q)
    rw [mul_add, mul_one]
    generalize 2 * q * (N / (2 * q)) = X at *
    omega

theorem isPowProdA_two_of_invol {q : ℕ} (hq : 0 < q) {τ : Perm α} (h : τ * τ = 1) {m : ℕ}
    (hm : 2 ≤ m) (hcard : τ.support.card = 4 * m) (hn : 4 * m + 8 * q + 4 ≤ Fintype.card α) :
    IsPowProdA q 2 τ := by
  obtain ⟨s, hs, hsq, hms, hsm⟩ := exists_odd_coprime q m hq
  haveI : NeZero s := ⟨hs.pos.ne'⟩
  obtain ⟨a, ha, hac⟩ := exists_klein_function s m hm hms
  obtain ⟨e⟩ : Nonempty (ZMod s × Kl ↪ α) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, ZMod.card, Kl]
    omega
  refine IsPowProdA.of_isConj (isConj_of_mul_self (τ := embHom e (vperm s a)) ?_ h ?_)
    (isPowProdA_embHom_vperm hs hsq e ha)
  · rw [← map_mul, vperm_mul_self, map_one]
  · rw [support_card_embHom, support_vperm, hac, hcard]

theorem invol_mul_of_disjoint {ρ₁ ρ₂ : Perm α} (h₁ : ρ₁ * ρ₁ = 1) (h₂ : ρ₂ * ρ₂ = 1)
    (hd : ρ₁.Disjoint ρ₂) :
    (ρ₁ * ρ₂) * (ρ₁ * ρ₂) = 1 ∧ (ρ₁ * ρ₂).support.card = ρ₁.support.card + ρ₂.support.card := by
  refine ⟨?_, ?_⟩
  · have hc := hd.commute
    calc ρ₁ * ρ₂ * (ρ₁ * ρ₂) = ρ₁ * (ρ₂ * ρ₁) * ρ₂ := by group
      _ = ρ₁ * (ρ₁ * ρ₂) * ρ₂ := by rw [hc.eq]
      _ = 1 := by rw [← mul_assoc, h₁, one_mul, h₂]
  · rw [hd.support_mul]
    exact Finset.card_union_of_disjoint (disjoint_iff_disjoint_support.1 hd)

theorem isPowProdA_four_of_invol {q : ℕ} (hq : 0 < q) {τ : Perm α} (h : τ * τ = 1)
    (he : sign τ = 1) (hn : 16 * q + 40 ≤ Fintype.card α) : IsPowProdA q 4 τ := by
  obtain ⟨m, hm⟩ := (sign_eq_one_iff_of_mul_self h).1 he
  have hle : τ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  by_cases hm1 : m ≤ 1
  · -- add a disjoint involution on 8 points
    obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (s := τ.supportᶜ) (n := 8)
      (by rw [Finset.card_compl]; omega)
    obtain ⟨ρ, hρ, hρs⟩ := exists_involution_support W 4 hWc
    have hd : τ.Disjoint ρ := by
      rw [disjoint_iff_disjoint_support, hρs]
      exact Finset.subset_compl_iff_disjoint_left.1 hW
    obtain ⟨h1, h2⟩ := invol_mul_of_disjoint h hρ hd
    have hA : IsPowProdA q 2 (τ * ρ) := isPowProdA_two_of_invol hq h1 (m := m + 2) (by omega)
      (by rw [h2, hm, hρs, hWc]; omega) (by omega)
    have hB : IsPowProdA q 2 ρ := isPowProdA_two_of_invol hq hρ (m := 2) le_rfl
      (by rw [hρs, hWc]) (by omega)
    have := hA.mul hB
    rwa [mul_assoc, hρ, mul_one] at this
  by_cases hbig : 4 * m + 8 * q + 4 ≤ Fintype.card α
  · exact (isPowProdA_two_of_invol hq h (m := m) (by omega) hm hbig).mono (by norm_num)
  · -- split into two involutions with disjoint supports
    set m₁ := m / 2 with hm₁
    set m₂ := m - m₁ with hm₂
    obtain ⟨W₁, -, hW₁⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
      (n := 4 * m₁) (by simp; omega)
    obtain ⟨W₂, hW₂, hW₂c⟩ := Finset.exists_subset_card_eq (s := W₁ᶜ) (n := 4 * m₂)
      (by rw [Finset.card_compl]; omega)
    obtain ⟨ρ₁, hρ₁, hρ₁s⟩ := exists_involution_support W₁ (2 * m₁) (by omega)
    obtain ⟨ρ₂, hρ₂, hρ₂s⟩ := exists_involution_support W₂ (2 * m₂) (by omega)
    have hd : ρ₁.Disjoint ρ₂ := by
      rw [disjoint_iff_disjoint_support, hρ₁s, hρ₂s]
      exact Finset.subset_compl_iff_disjoint_left.1 hW₂
    obtain ⟨h1, h2⟩ := invol_mul_of_disjoint hρ₁ hρ₂ hd
    have hA : IsPowProdA q 2 ρ₁ := isPowProdA_two_of_invol hq hρ₁ (m := m₁) (by omega)
      (by rw [hρ₁s, hW₁]) (by omega)
    have hB : IsPowProdA q 2 ρ₂ := isPowProdA_two_of_invol hq hρ₂ (m := m₂) (by omega)
      (by rw [hρ₂s, hW₂c]) (by omega)
    have hconj : IsConj (ρ₁ * ρ₂) τ := by
      apply isConj_of_mul_self h1 h
      rw [h2, hρ₁s, hρ₂s, hW₁, hW₂c, hm]; omega
    exact IsPowProdA.of_isConj hconj (hA.mul hB)

end NikolovSegal.PowerWidth
