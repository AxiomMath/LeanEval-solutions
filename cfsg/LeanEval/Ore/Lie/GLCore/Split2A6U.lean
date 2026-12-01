module

public import LeanEval.Ore.Lie.GLCore.Split2A6Count
public import LeanEval.Ore.Lie.GLCore.Split2PhaseU

/-!
# split_two, regime A, `N = 6`: choice of `U` with exact counting
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

/-- The set of forbidden vectors. -/
@[expose] def badSet {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (c0 : Fin N → K)
    (W : Submodule K (Fin N → K)) (P : Set (Fin N → K)) : Set (Fin N → K) :=
  ((W ⊔ W.map (Tl A) : Submodule K _) : Set _) ∪ ((W.comap (Matrix.mulVecLin (Ai - 1)) : Submodule K _) : Set _) ∪
    {u | ∃ τ ∈ W.map (Tl A), u = c0 + τ} ∪ P

theorem goodU_of_not_mem {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (c0 : Fin N → K)
    (W : Submodule K (Fin N → K)) (P : Set (Fin N → K)) (u : Fin N → K)
    (hu : u ∉ badSet A Ai c0 W P) : GoodU A Ai c0 W u ∧ u ∉ P := by
  refine ⟨⟨fun h => hu (Or.inl (Or.inl (Or.inl h))), fun h => hu (Or.inl (Or.inl (Or.inr h))), ?_⟩,
    fun h => hu (Or.inr h)⟩
  intro τ hτ hh
  exact hu (Or.inl (Or.inr ⟨τ, hτ, hh⟩))


theorem exists_U6 [Finite K] (hK : Nat.card K = 2)
    (A Ai : Matrix (Fin 6) (Fin 6) K) (c0 : Fin 6 → K) (W : Submodule K (Fin 6 → K))
    (P : Set (Fin 6 → K))
    (hZd : finrank K ↥(W.map (Tl A)) ≤ 1)
    (hGd : finrank K ↥(W.comap (Matrix.mulVecLin (Ai - 1))) ≤ 4)
    (hYd : finrank K ↥(W ⊔ W.map (Tl A)) ≤ 4)
    (hYG : 2 ≤ finrank K ↥((W ⊔ W.map (Tl A)) ⊓ W.comap (Matrix.mulVecLin (Ai - 1))))
    (r' : ℕ) (hP : (P \ ((W ⊔ W.map (Tl A) : Submodule K _) : Set (Fin 6 → K))).ncard ≤ r')
    (hr9 : r' ≤ 9)
    (hr5 : finrank K ↥(W.comap (Matrix.mulVecLin (Ai - 1))) = 4 → r' ≤ 5) :
    ∃ u₁ u₂ : Fin 6 → K, GoodU A Ai c0 W u₁ ∧ GoodU A Ai c0 W u₂ ∧ GoodU A Ai c0 W (u₁ + u₂) ∧
      u₁ ∉ P ∧ u₂ ∉ P ∧ u₁ + u₂ ∉ P := by
  classical
  set Y : Submodule K (Fin 6 → K) := W ⊔ W.map (Tl A) with hY
  set G : Submodule K (Fin 6 → K) := W.comap (Matrix.mulVecLin (Ai - 1)) with hG
  set Z : Submodule K (Fin 6 → K) := W.map (Tl A) with hZ
  set C : Set (Fin 6 → K) := {u | ∃ τ ∈ Z, u = c0 + τ} with hC
  have hVc : Nat.card (Fin 6 → K) = 64 := by rw [natCard_vec hK]; norm_num
  have hYc : (Y : Set (Fin 6 → K)).ncard ≤ 16 := by
    rw [ncard_submodule hK]
    calc 2 ^ finrank K ↥Y ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hYd
      _ = 16 := by norm_num
  have hGc : (G : Set (Fin 6 → K)).ncard = 2 ^ finrank K ↥G := ncard_submodule hK G
  have hCc : C.ncard ≤ 2 := by
    have : AffLE (K := K) C 1 := by
      refine ⟨c0, Z, hZd, ?_⟩
      rintro s ⟨τ, hτ, rfl⟩
      simpa using hτ
    simpa using this.ncard_le hK
  have hYGc : 4 ≤ (↑(Y ⊓ G) : Set (Fin 6 → K)).ncard := by
    rw [ncard_submodule hK]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ finrank K ↥(Y ⊓ G) := Nat.pow_le_pow_right (by norm_num) hYG
  have hF : badSet A Ai c0 W P ⊆ ((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))) ∪ C ∪ (P \ (Y : Set (Fin 6 → K))) := by
    intro u hu
    rcases hu with ((hu | hu) | hu) | hu
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inl (Or.inr hu))
    · exact Or.inl (Or.inr hu)
    · by_cases hy : u ∈ (Y : Set (Fin 6 → K))
      · exact Or.inl (Or.inl (Or.inl hy))
      · exact Or.inr ⟨hu, hy⟩
  have hUG : ((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))).ncard + (↑(Y ⊓ G) : Set (Fin 6 → K)).ncard =
      (Y : Set (Fin 6 → K)).ncard + (G : Set (Fin 6 → K)).ncard := by
    have := Set.ncard_union_add_ncard_inter (Y : Set (Fin 6 → K)) (G : Set (Fin 6 → K))
      (Set.toFinite _) (Set.toFinite _)
    simpa using this
  have hFc : (badSet A Ai c0 W P).ncard ≤ ((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))).ncard + 2 + r' := by
    refine (Set.ncard_le_ncard hF (Set.toFinite _)).trans ?_
    have u1 := Set.ncard_union_le (((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))) ∪ C) (P \ (Y : Set (Fin 6 → K)))
    have u2 := Set.ncard_union_le ((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))) C
    omega
  by_cases hG3 : finrank K ↥G ≤ 3
  · -- crude
    have hG8 : (G : Set (Fin 6 → K)).ncard ≤ 8 := by
      rw [hGc]
      calc 2 ^ finrank K ↥G ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hG3
        _ = 8 := by norm_num
    have hFlt : 2 * (badSet A Ai c0 W P).ncard < Nat.card (Fin 6 → K) := by
      rw [hVc]; omega
    obtain ⟨u₁, u₂, h1, h2, h3⟩ := exists_pair_avoid _ hFlt
    exact ⟨u₁, u₂, (goodU_of_not_mem A Ai c0 W P _ h1).1, (goodU_of_not_mem A Ai c0 W P _ h2).1,
      (goodU_of_not_mem A Ai c0 W P _ h3).1, (goodU_of_not_mem A Ai c0 W P _ h1).2,
      (goodU_of_not_mem A Ai c0 W P _ h2).2, (goodU_of_not_mem A Ai c0 W P _ h3).2⟩

  · -- refined
    have hG4 : finrank K ↥G = 4 := by omega
    have hr5' := hr5 hG4
    have hG16 : (G : Set (Fin 6 → K)).ncard = 16 := by rw [hGc, hG4]; norm_num
    have hdbl : ∀ v : Fin 6 → K, v + v = 0 := fun v => by
      rw [← two_smul K v, card_two_char hK, zero_smul]
    -- helper: finish from u₁ ∉ F once the leftover bound is known
    have finish : ∀ u₁ : Fin 6 → K, u₁ ∉ badSet A Ai c0 W P →
        (badSet A Ai c0 W P \ ((G : Set (Fin 6 → K)) ∪ (fun x => u₁ + x) '' (G : Set (Fin 6 → K)))).ncard
          ≤ 15 →
        ∃ u₁ u₂ : Fin 6 → K, GoodU A Ai c0 W u₁ ∧ GoodU A Ai c0 W u₂ ∧ GoodU A Ai c0 W (u₁ + u₂) ∧
          u₁ ∉ P ∧ u₂ ∉ P ∧ u₁ + u₂ ∉ P := by
      intro u₁ hu₁ hB
      obtain ⟨u₂, h2, h3⟩ := pair_generic hK G (badSet A Ai c0 W P)
        (fun x hx => Or.inl (Or.inl (Or.inr hx))) u₁ (by
          have : Nat.card ↥G = 16 := (Nat.card_coe_set_eq (G : Set (Fin 6 → K))).trans hG16
          rw [this, hVc]; omega)
      exact ⟨u₁, u₂, (goodU_of_not_mem A Ai c0 W P _ hu₁).1, (goodU_of_not_mem A Ai c0 W P _ h2).1,
        (goodU_of_not_mem A Ai c0 W P _ h3).1, (goodU_of_not_mem A Ai c0 W P _ hu₁).2,
        (goodU_of_not_mem A Ai c0 W P _ h2).2, (goodU_of_not_mem A Ai c0 W P _ h3).2⟩
    by_cases hYle : Y ≤ G
    · -- Y ⊆ G
      have hYGs : (Y : Set (Fin 6 → K)) ⊆ (G : Set (Fin 6 → K)) := fun x hx => hYle hx
      have hUY : ((Y : Set (Fin 6 → K)) ∪ (G : Set (Fin 6 → K))).ncard = 16 := by
        rw [Set.union_eq_self_of_subset_left hYGs]; exact hG16
      have hFc' : (badSet A Ai c0 W P).ncard ≤ 16 + 2 + r' := by omega
      obtain ⟨u₁, hu₁⟩ := exists_not_mem_of_ncard_lt (badSet A Ai c0 W P) (by rw [hVc]; omega)
      apply finish u₁ hu₁
      have hsub : badSet A Ai c0 W P \ ((G : Set (Fin 6 → K)) ∪ (fun x => u₁ + x) '' (G : Set (Fin 6 → K)))
          ⊆ C ∪ (P \ (Y : Set (Fin 6 → K))) := by
        intro u ⟨hu, hn⟩
        rcases hu with ((hu | hu) | hu) | hu
        · exact absurd (Or.inl (hYGs hu)) hn
        · exact absurd (Or.inl hu) hn
        · exact Or.inl hu
        · refine Or.inr ⟨hu, fun hy => hn (Or.inl (hYGs hy))⟩
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      have := Set.ncard_union_le C (P \ (Y : Set (Fin 6 → K)))
      omega
    · -- some y ∈ Y \ G
      obtain ⟨y, hyY, hyG⟩ : ∃ y ∈ Y, y ∉ G := by
        by_contra hcon; push Not at hcon; exact hYle (fun x hx => hcon x hx)
      set Cy : Set (Fin 6 → K) := (fun x => y + x) '' (G : Set (Fin 6 → K)) with hCy
      have hCy16 : Cy.ncard = 16 := by
        rw [hCy, Set.ncard_image_of_injective _ (add_right_injective y)]; exact hG16
      have hGCy : Disjoint (G : Set (Fin 6 → K)) Cy := by
        rw [Set.disjoint_left]
        rintro x hx ⟨g, hg, rfl⟩
        apply hyG
        have : y = (y + g) + g := by rw [add_assoc, hdbl, add_zero]
        rw [this]; exact G.add_mem hx hg
      have hYsub : ∀ a ∈ Y, ∀ b ∈ Y, a + b ∈ Y := fun a ha b hb => Y.add_mem ha hb
      have hYCy : (Y : Set (Fin 6 → K)) ∩ Cy = (fun x => y + x) '' ((Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K))) := by
        ext x
        constructor
        · rintro ⟨hxY, g, hg, rfl⟩
          refine ⟨g, ⟨?_, hg⟩, rfl⟩
          have : g = y + (y + g) := by rw [← add_assoc, hdbl, zero_add]
          rw [this]; exact Y.add_mem hyY hxY
        · rintro ⟨g, ⟨hgY, hgG⟩, rfl⟩
          exact ⟨Y.add_mem hyY hgY, g, hgG, rfl⟩
      have hYGc2 : (Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K)) = ↑(Y ⊓ G) := rfl
      have hYCyc : ((Y : Set (Fin 6 → K)) ∩ Cy).ncard = (↑(Y ⊓ G) : Set (Fin 6 → K)).ncard := by
        rw [hYCy, Set.ncard_image_of_injective _ (add_right_injective y), hYGc2]
      have hd3 : finrank K ↥(Y ⊓ G) ≤ 3 := by
        have hlt : Y ⊓ G < Y := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          apply hyG
          have : y ∈ Y ⊓ G := by rw [heq]; exact hyY
          exact this.2
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hYG8 : (↑(Y ⊓ G) : Set (Fin 6 → K)).ncard ≤ 8 := by
        rw [ncard_submodule hK]
        calc 2 ^ finrank K ↥(Y ⊓ G) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hd3
          _ = 8 := by norm_num
      -- choice of u₁ in the coset y + G
      have hex : ∃ u₁ ∈ Cy, u₁ ∉ badSet A Ai c0 W P := by
        have hsub : badSet A Ai c0 W P ∩ Cy ⊆ ((Y : Set (Fin 6 → K)) ∩ Cy) ∪ C ∪ (P \ (Y : Set (Fin 6 → K))) := by
          rintro u ⟨hu, hCyu⟩
          rcases hu with ((hu | hu) | hu) | hu
          · exact Or.inl (Or.inl ⟨hu, hCyu⟩)
          · exact absurd hCyu (Set.disjoint_left.mp hGCy hu)
          · exact Or.inl (Or.inr hu)
          · by_cases hy : u ∈ (Y : Set (Fin 6 → K))
            · exact Or.inl (Or.inl ⟨hy, hCyu⟩)
            · exact Or.inr ⟨hu, hy⟩
        have hlt : (badSet A Ai c0 W P ∩ Cy).ncard < Cy.ncard := by
          refine lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) ?_
          have u1 := Set.ncard_union_le (((Y : Set (Fin 6 → K)) ∩ Cy) ∪ C) (P \ (Y : Set (Fin 6 → K)))
          have u2 := Set.ncard_union_le ((Y : Set (Fin 6 → K)) ∩ Cy) C
          omega
        obtain ⟨e, he, hne⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
        exact ⟨e, he, fun h => hne ⟨h, he⟩⟩
      obtain ⟨u₁, hu₁Cy, hu₁⟩ := hex
      apply finish u₁ hu₁
      have hcoset : (fun x => u₁ + x) '' (G : Set (Fin 6 → K)) = Cy := by
        obtain ⟨g₀, hg₀, rfl⟩ := hu₁Cy
        ext x
        constructor
        · rintro ⟨g, hg, rfl⟩
          refine ⟨g₀ + g, G.add_mem hg₀ hg, ?_⟩
          simp only [add_assoc]
        · rintro ⟨g, hg, rfl⟩
          refine ⟨g₀ + g, G.add_mem hg₀ hg, ?_⟩
          show y + g₀ + (g₀ + g) = y + g
          rw [add_assoc, ← add_assoc g₀ g₀, hdbl, zero_add]
      rw [hcoset]
      have hsub : badSet A Ai c0 W P \ ((G : Set (Fin 6 → K)) ∪ Cy) ⊆
          ((Y : Set (Fin 6 → K)) \ ((G : Set (Fin 6 → K)) ∪ Cy)) ∪ C ∪ (P \ (Y : Set (Fin 6 → K))) := by
        rintro u ⟨hu, hn⟩
        rcases hu with ((hu | hu) | hu) | hu
        · exact Or.inl (Or.inl ⟨hu, hn⟩)
        · exact absurd (Or.inl hu) hn
        · exact Or.inl (Or.inr hu)
        · by_cases hy : u ∈ (Y : Set (Fin 6 → K))
          · exact Or.inl (Or.inl ⟨hy, hn⟩)
          · exact Or.inr ⟨hu, hy⟩
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      have hYdiff : ((Y : Set (Fin 6 → K)) \ ((G : Set (Fin 6 → K)) ∪ Cy)).ncard ≤ 8 := by
        have h1 := Set.ncard_inter_add_ncard_diff_eq_ncard (Y : Set (Fin 6 → K))
          ((G : Set (Fin 6 → K)) ∪ Cy) (Set.toFinite _)
        have h2 : ((Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K))) ∪ ((Y : Set (Fin 6 → K)) ∩ Cy) ⊆
            (Y : Set (Fin 6 → K)) ∩ ((G : Set (Fin 6 → K)) ∪ Cy) := by
          rintro x (⟨hx, hg⟩ | ⟨hx, hc⟩)
          · exact ⟨hx, Or.inl hg⟩
          · exact ⟨hx, Or.inr hc⟩
        have h3 : Disjoint ((Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K))) ((Y : Set (Fin 6 → K)) ∩ Cy) :=
          Set.disjoint_of_subset (Set.inter_subset_right) (Set.inter_subset_right) hGCy
        have h4 := Set.ncard_union_eq h3 (Set.toFinite _) (Set.toFinite _)
        have h5 := Set.ncard_le_ncard h2 (Set.toFinite _)
        have e1 : ((Y : Set (Fin 6 → K)) ∩ Cy).ncard = ((Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K))).ncard := by
          rw [hYCyc, ← hYGc2]
        have e2 : 4 ≤ ((Y : Set (Fin 6 → K)) ∩ (G : Set (Fin 6 → K))).ncard := by
          rw [hYGc2]; exact hYGc
        omega
      have u1 := Set.ncard_union_le (((Y : Set (Fin 6 → K)) \ ((G : Set (Fin 6 → K)) ∪ Cy)) ∪ C) (P \ (Y : Set (Fin 6 → K)))
      have u2 := Set.ncard_union_le ((Y : Set (Fin 6 → K)) \ ((G : Set (Fin 6 → K)) ∪ Cy)) C
      omega

end CFSG.LeanEval.Ore.GLCore
