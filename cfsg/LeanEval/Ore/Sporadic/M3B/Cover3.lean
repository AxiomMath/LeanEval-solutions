module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Set.Card

/-!
# A group covered by three subgroups with small pairwise intersections

`card_le_of_three_cover`: if `G = A ∪ B ∪ C` for subgroups with all pairwise intersections inside a
subgroup `E ≤ A ⊓ B ⊓ C`, and `|E| ≤ m` and `|A|, |B|, |C| ≤ 4m`, then `|G| ≤ 4m`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G] [Finite G]

/-- A group is not the union of two proper subgroups. -/
theorem eq_top_of_union_two (H K : Subgroup G) (h : ∀ g, g ∈ H ∨ g ∈ K) : H = ⊤ ∨ K = ⊤ := by
  by_contra hne
  push Not at hne
  obtain ⟨hH, hK⟩ := hne
  obtain ⟨x, -, hx⟩ := (SetLike.lt_iff_le_and_exists.mp (lt_top_iff_ne_top.mpr hH)).2
  obtain ⟨y, -, hy⟩ := (SetLike.lt_iff_le_and_exists.mp (lt_top_iff_ne_top.mpr hK)).2
  have hxK : x ∈ K := (h x).resolve_left hx
  have hyH : y ∈ H := (h y).resolve_right hy
  rcases h (x * y) with hxy | hxy
  · exact hx (by simpa using H.mul_mem hxy (H.inv_mem hyH))
  · exact hy (by simpa using K.mul_mem (K.inv_mem hxK) hxy)

/-- The private part of one subgroup lies in a single coset of `E`. -/
theorem private_subset {A B C E : Subgroup G} (hcov : ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C)
    (hBC : B ⊓ C ≤ E) {a b : G} (ha : a ∈ A) (haB : a ∉ B) (hb : b ∈ B) (hbA : b ∉ A)
    (hbC : b ∉ C) {b' : G} (hb' : b' ∈ B) (hb'A : b' ∉ A) (hb'C : b' ∉ C) :
    b⁻¹ * b' ∈ E := by
  have key : ∀ {c : G}, c ∈ B → c ∉ A → a * c ∈ C := by
    intro c hc hcA
    rcases hcov (a * c) with h | h | h
    · exact absurd (by simpa using A.mul_mem (A.inv_mem ha) h) hcA
    · exact absurd (by simpa using B.mul_mem h (B.inv_mem hc)) haB
    · exact h
  have h1 := key hb hbA
  have h2 := key hb' hb'A
  apply hBC
  refine ⟨B.mul_mem (B.inv_mem hb) hb', ?_⟩
  have := C.mul_mem (C.inv_mem h1) h2
  simpa [mul_assoc] using this

theorem ncard_private_le {A B C E : Subgroup G} (hcov : ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C)
    (hBC : B ⊓ C ≤ E) {a b : G} (ha : a ∈ A) (haB : a ∉ B) (hb : b ∈ B) (hbA : b ∉ A)
    (hbC : b ∉ C) :
    {x : G | x ∈ B ∧ x ∉ A ∧ x ∉ C}.ncard ≤ Nat.card E := by
  have hsub : {x : G | x ∈ B ∧ x ∉ A ∧ x ∉ C} ⊆ (fun e => b * e) '' (E : Set G) := by
    rintro x ⟨hx, hxA, hxC⟩
    exact ⟨b⁻¹ * x, private_subset hcov hBC ha haB hb hbA hbC hx hxA hxC, by simp⟩
  calc {x : G | x ∈ B ∧ x ∉ A ∧ x ∉ C}.ncard ≤ ((fun e => b * e) '' (E : Set G)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (E : Set G).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card E := Nat.card_coe_set_eq (E : Set G) ▸ rfl

theorem card_le_of_three_cover (A B C E : Subgroup G) (hcov : ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C)
    (hAB : A ⊓ B ≤ E) (hAC : A ⊓ C ≤ E) (hBC : B ⊓ C ≤ E) {m : ℕ} (hEm : Nat.card E ≤ m)
    (hA : Nat.card A ≤ 4 * m) (hB : Nat.card B ≤ 4 * m)
    (hC : Nat.card C ≤ 4 * m) : Nat.card G ≤ 4 * m := by
  -- if one subgroup has no private element, the other two cover `G`
  by_cases pA : ∃ a, a ∈ A ∧ a ∉ B ∧ a ∉ C
  swap
  · push Not at pA
    have h2 : ∀ g, g ∈ B ∨ g ∈ C := fun g => by
      rcases hcov g with h | h | h
      · by_cases hb : g ∈ B
        · exact Or.inl hb
        · exact Or.inr (pA g h hb)
      · exact Or.inl h
      · exact Or.inr h
    rcases eq_top_of_union_two B C h2 with h | h
    · rw [← Subgroup.card_top (G := G), ← h]; exact hB
    · rw [← Subgroup.card_top (G := G), ← h]; exact hC
  by_cases pB : ∃ b, b ∈ B ∧ b ∉ A ∧ b ∉ C
  swap
  · push Not at pB
    have h2 : ∀ g, g ∈ A ∨ g ∈ C := fun g => by
      rcases hcov g with h | h | h
      · exact Or.inl h
      · by_cases ha : g ∈ A
        · exact Or.inl ha
        · exact Or.inr (pB g h ha)
      · exact Or.inr h
    rcases eq_top_of_union_two A C h2 with h | h
    · rw [← Subgroup.card_top (G := G), ← h]; exact hA
    · rw [← Subgroup.card_top (G := G), ← h]; exact hC
  by_cases pC : ∃ c, c ∈ C ∧ c ∉ A ∧ c ∉ B
  swap
  · push Not at pC
    have h2 : ∀ g, g ∈ A ∨ g ∈ B := fun g => by
      rcases hcov g with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · by_cases ha : g ∈ A
        · exact Or.inl ha
        · exact Or.inr (pC g h ha)
    rcases eq_top_of_union_two A B h2 with h | h
    · rw [← Subgroup.card_top (G := G), ← h]; exact hA
    · rw [← Subgroup.card_top (G := G), ← h]; exact hB
  obtain ⟨a, ha, haB, haC⟩ := pA
  obtain ⟨b, hb, hbA, hbC⟩ := pB
  obtain ⟨c, hc, hcA, hcB⟩ := pC
  have hcovBAC : ∀ g, g ∈ B ∨ g ∈ A ∨ g ∈ C := fun g => by
    have := hcov g; tauto
  -- private parts
  have nB := ncard_private_le hcov hBC ha haB hb hbA hbC
  have nA := ncard_private_le hcovBAC hAC hb hbA ha haB haC
  have nC := ncard_private_le (A := A) (B := C) (C := B) (fun g => by
    have := hcov g; tauto) ((inf_comm C B).le.trans hBC) ha haC hc hcA hcB
  -- `G` is `E` plus the three private parts
  have hsub : (Set.univ : Set G) ⊆ (E : Set G) ∪ {x | x ∈ A ∧ x ∉ B ∧ x ∉ C} ∪
      {x | x ∈ B ∧ x ∉ A ∧ x ∉ C} ∪ {x | x ∈ C ∧ x ∉ A ∧ x ∉ B} := by
    intro g _
    simp only [Set.mem_union, Set.mem_setOf_eq, SetLike.mem_coe]
    by_cases hgA : g ∈ A <;> by_cases hgB : g ∈ B <;> by_cases hgC : g ∈ C
    · exact Or.inl (Or.inl (Or.inl (hAB ⟨hgA, hgB⟩)))
    · exact Or.inl (Or.inl (Or.inl (hAB ⟨hgA, hgB⟩)))
    · exact Or.inl (Or.inl (Or.inl (hAC ⟨hgA, hgC⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hgA, hgB, hgC⟩))
    · exact Or.inl (Or.inl (Or.inl (hBC ⟨hgB, hgC⟩)))
    · exact Or.inl (Or.inr ⟨hgB, hgA, hgC⟩)
    · exact Or.inr ⟨hgC, hgA, hgB⟩
    · exfalso; rcases hcov g with h | h | h
      · exact hgA h
      · exact hgB h
      · exact hgC h
  have hE : (E : Set G).ncard = Nat.card E := Nat.card_coe_set_eq (E : Set G) ▸ rfl
  have hG : (Set.univ : Set G).ncard = Nat.card G := Set.ncard_univ G
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have u1 := Set.ncard_union_le ((E : Set G) ∪ {x | x ∈ A ∧ x ∉ B ∧ x ∉ C} ∪
      {x | x ∈ B ∧ x ∉ A ∧ x ∉ C}) {x | x ∈ C ∧ x ∉ A ∧ x ∉ B}
  have u2 := Set.ncard_union_le ((E : Set G) ∪ {x | x ∈ A ∧ x ∉ B ∧ x ∉ C})
      {x | x ∈ B ∧ x ∉ A ∧ x ∉ C}
  have u3 := Set.ncard_union_le (E : Set G) {x | x ∈ A ∧ x ∉ B ∧ x ∉ C}
  omega

end CFSG.LeanEval.Ore.M3B
