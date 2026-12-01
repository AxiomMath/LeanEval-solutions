module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.CountProd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.CountDiag
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift

/-! # `#{M coatom, M ⊔ N = ⊤, [G:M] = e} ≤ e^K` (NS07 §5, Lemmas `M0`(i), `M(e)`) -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- A complement of a normal subgroup `N` has index `|N|`. -/
theorem index_eq_card_of_compl {G : Type u} [Group G] [Finite G] (N M : Subgroup G) [N.Normal]
    (h1 : M ⊔ N = ⊤) (h2 : M ⊓ N = ⊥) : M.index = Nat.card N := by
  have a := Subgroup.card_mul_index M
  have b := Subgroup.card_mul_index N
  have c : N.relIndex M = N.relIndex (M ⊔ N) := (Subgroup.relIndex_sup_right (H := M) (K := N)).symm
  rw [h1, Subgroup.relIndex_top_right] at c
  have d : N.relIndex M = Nat.card M := by
    rw [Subgroup.relIndex, show N.subgroupOf M = ⊥ by
      rw [← Subgroup.inf_subgroupOf_right, inf_comm, h2]; simp]
    simp [Subgroup.index_bot]
  have hM := Nat.card_pos (α := M)
  have hN := Nat.card_pos (α := N)
  rw [d] at c
  rw [← c] at b
  have : Nat.card M * M.index = Nat.card M * Nat.card N := by
    rw [a, ← b]; ring
  exact Nat.eq_of_mul_eq_mul_left hM this

/-- Complements of `N` (`D = ⊥`): at most `|N|^d` (and they have index `|N|`). -/
theorem card_compl_le {G : Type u} [Group G] [Finite G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N : Subgroup G) [N.Normal] (e : ℕ) :
    Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = ⊥ ∧ M.index = e} ≤ e ^ d := by
  by_cases hex : ∃ M : Subgroup G, IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = ⊥ ∧ M.index = e
  · obtain ⟨M, -, h1, h2, h3⟩ := hex
    have he : e = Nat.card N := h3.symm.trans (index_eq_card_of_compl N M h1 h2)
    subst he
    have := KeyThm.card_complements_le g hg N ⊥
    simp only [bot_le, true_and] at this
    refine le_trans (Nat.card_le_card_of_injective
      (fun M => (⟨M.1, M.2.2.2.1, M.2.2.1⟩ : {K : Subgroup G // K ⊓ N = ⊥ ∧ K ⊔ N = ⊤})) ?_) ?_
    · intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · refine this.trans (le_of_eq ?_)
      congr 1
      have h : (⊥ : Subgroup G).subgroupOf N = ⊥ := Subgroup.bot_subgroupOf N
      have h2 : Nat.card (N ⧸ (⊥ : Subgroup G).subgroupOf N) = ((⊥ : Subgroup G).subgroupOf N).index := rfl
      rw [h2, h, Subgroup.index_bot]
  · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨M, h⟩ => hex ⟨M, h⟩⟩)]
    exact Nat.zero_le _

theorem exists_card_coatoms_le (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (d : ℕ) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (N : Subgroup G) (n : ℕ) (T : Fin n → Subgroup G),
      NonabSetup N T → ∀ e : ℕ,
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} ≤ e ^ K := by
  obtain ⟨K1, h1⟩ := card_prodType_le hM
  obtain ⟨K2, h2⟩ := card_diagType_le hB
  refine ⟨max d (max K1 K2) + 2, fun G _ _ g hg N n T hS e => ?_⟩
  haveI := hS.normal
  by_cases he : e ≤ 1
  · have : IsEmpty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} := by
      refine ⟨fun ⟨M, hM', _, hi⟩ => ?_⟩
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have : M.index = 1 := by omega
      exact hM'.1 (Subgroup.index_eq_one.1 this)
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  have he2 : 2 ≤ e := by omega
  set K := max d (max K1 K2)
  -- split into three types
  have hle : Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} ≤
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = ⊥ ∧ M.index = e} +
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ ⊥ ∧ IsProdType N T M ∧
        M.index = e} +
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ ¬ IsProdType N T M ∧ M.index = e} := by
    classical
    haveI : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    haveI := Fintype.ofFinite (Subgroup G)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (Finset.card_le_card ?_)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hM ⊢
    by_cases hb : M ⊓ N = ⊥
    · exact Or.inl (Or.inl ⟨hM.1, hM.2.1, hb, hM.2.2⟩)
    · by_cases hp : IsProdType N T M
      · exact Or.inl (Or.inr ⟨hM.1, hM.2.1, hb, hp, hM.2.2⟩)
      · exact Or.inr ⟨hM.1, hM.2.1, hp, hM.2.2⟩
  have a := card_compl_le g hg N e
  have b := h1 G N n T hS e
  have c := h2 G N n T hS e
  have hm : ∀ k ≤ K, e ^ k ≤ e ^ K := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have h3 : 3 ≤ e ^ 2 := by nlinarith
  calc _ ≤ _ := hle
    _ ≤ e ^ K + e ^ K + e ^ K := by
        have := hm d (le_max_left _ _)
        have := hm K1 (by simp [K])
        have := hm K2 (by simp [K])
        omega
    _ = 3 * e ^ K := by ring
    _ ≤ e ^ 2 * e ^ K := Nat.mul_le_mul_right _ h3
    _ = e ^ (K + 2) := by ring
