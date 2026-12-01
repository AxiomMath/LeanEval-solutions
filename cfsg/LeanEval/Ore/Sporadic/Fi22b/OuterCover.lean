module

public import LeanEval.Ore.Sporadic.ClassPartition
public import LeanEval.Ore.Sporadic.Fi22b.OuterCent

/-!
# Fi22:2: class-counting cover of the outer coset

`cover_of_classes`: pairwise non-conjugate representatives inside a conjugation-closed set `S`, whose
classes (of size at least `|G| / cᵢ`) total at least `|S|`, meet every conjugacy class of `S`.
`outer_cover_fi22R`: the instance `G = fi22R`, `S = fi22R \ fi22P`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem cover_of_classes [Finite G] {ι : Type*} [Fintype ι] (S : Set G)
    (hS : ∀ a b, IsConj a b → a ∈ S → b ∈ S) (r : ι → G) (c : ι → ℕ) (hr : ∀ i, r i ∈ S)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hc : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hsum : S.ncard ≤ ∑ i, Nat.card G / c i) :
    ∀ s ∈ S, ∃ i, IsConj (r i) s := by
  classical
  have := Fintype.ofFinite G
  let F : ι → Finset G := fun i => Finset.univ.filter (fun x => IsConj (r i) x)
  have hcls : ∀ i, Nat.card G / c i ≤ (F i).card := by
    intro i
    refine (card_div_le_card_conj_class (r i) (c i) (hc i)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hne i j hij (hi.trans hj.symm)
  have hsub : (Finset.univ.biUnion F) ⊆ S.toFinset := by
    intro x hx
    simp only [Finset.mem_biUnion, F, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    simpa using hS _ _ hi (hr i)
  have hcard : S.toFinset.card ≤ (Finset.univ.biUnion F).card := by
    rw [← Set.ncard_eq_toFinset_card' S, Finset.card_biUnion hdisj]
    exact hsum.trans (Finset.sum_le_sum fun i _ => hcls i)
  intro s hs
  by_contra hcon
  push Not at hcon
  have hnot : s ∉ Finset.univ.biUnion F := by
    simp only [Finset.mem_biUnion, F, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    exact hcon
  have hlt : Finset.univ.biUnion F ⊂ S.toFinset :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hnot (h ▸ by simpa using hs)⟩
  exact absurd (Finset.card_lt_card hlt) (not_lt.2 hcard)

end CFSG.LeanEval.Ore

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem outer_cover_fi22R {ι : Type*} [Fintype ι] (r : ι → ↥fi22R) (b : ι → ℕ)
    (hr : ∀ i, (r i).1 ∉ fi22P)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hb : ∀ i, Nat.card {h : fi22P // h.1 * (r i).1 = (r i).1 * h.1} ≤ b i)
    (hsum : 64561751654400 ≤ ∑ i, 129123503308800 / (2 * b i)) :
    ∀ x : ↥fi22R, x.1 ∉ fi22P → ∃ i, IsConj (r i) x := by
  classical
  have hP : (fi22P.subgroupOf fi22R).Normal := fi22R_semidirect.1
  let S : Set ↥fi22R := {x | x.1 ∉ fi22P}
  have hS : ∀ a y : ↥fi22R, IsConj a y → a ∈ S → y ∈ S := by
    intro a y hay ha hy
    apply ha
    obtain ⟨c, hc⟩ := isConj_iff.1 hay
    have h1 := hP.conj_mem y (Subgroup.mem_subgroupOf.2 hy) c⁻¹
    have h2 : c⁻¹ * y * c⁻¹⁻¹ = a := by rw [← hc]; group
    rw [h2] at h1
    exact Subgroup.mem_subgroupOf.1 h1
  have hcard : S.ncard ≤ 64561751654400 := by
    have h := Set.ncard_add_ncard_compl ((fi22P.subgroupOf fi22R : Subgroup ↥fi22R) : Set ↥fi22R)
    have h1 : ((fi22P.subgroupOf fi22R : Subgroup ↥fi22R) : Set ↥fi22R).ncard = 64561751654400 := by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe fi22P_le_R).toEquiv, card_fi22P]
    have h2 : S = ((fi22P.subgroupOf fi22R : Subgroup ↥fi22R) : Set ↥fi22R)ᶜ := by
      ext x; simp [S, Subgroup.mem_subgroupOf]
    rw [h2]
    rw [card_fi22R] at h
    have := h
    omega
  have := CFSG.LeanEval.Ore.cover_of_classes S hS r (fun i => 2 * b i) hr hne
    (fun i => (cent_le_fi22R (r i) (hb i)))
    (by rw [card_fi22R]; exact hcard.trans hsum)
  exact this

end CFSG.LeanEval.Ore.Fi22S
