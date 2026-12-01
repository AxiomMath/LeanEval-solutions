module

public import LeanEval.FiveTransitive.G2RadK

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The root set of the radical: `ρ` together with the four roots `(1, i)`. -/
@[expose] def g2RadSet : Set (Fin Tag.G2.rank → ℤ) := insert g2Rho (Set.range g2Rad)

theorem g2RadSet_closed : ∀ α ∈ g2RadSet, ∀ β ∈ g2RadSet, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    IsRoot .G2 (a • α + b • β) → a • α + b • β ∈ g2RadSet := by
  intro α hα β hβ a b ha hb h
  rcases hα with rfl | ⟨i, rfl⟩ <;> rcases hβ with rfl | ⟨j, rfl⟩
  · exact (g2_comb_rho_rho ha hb h).elim
  · exact (g2_comb_rho' ha hb h).elim
  · exact (g2_comb_rho ha hb h).elim
  · obtain ⟨rfl, rfl, rfl⟩ := g2_comb_root ha hb h
    simp only [one_smul]
    rw [g2Rad_add_par]
    exact Or.inl rfl

theorem g2RadSet_pos : ∀ α ∈ g2RadSet, IsRoot .G2 α ∧ 0 < height α := by
  rintro α (rfl | ⟨i, rfl⟩)
  · refine ⟨isRoot_g2Rho, ?_⟩
    change 0 < ∑ j : Fin 2, g2Rho j
    simp [Fin.sum_univ_two, g2Rho, G2Aux.g2Rho]
  · refine ⟨isRoot_g2Rad i, ?_⟩
    change 0 < ∑ j : Fin 2, g2Rad i j
    simp [Fin.sum_univ_two, g2Rad, G2Aux.g2Rad]
    omega

theorem g2RadSet_ncard : g2RadSet.ncard = 5 := by
  have h1 : g2Rho ∉ Set.range g2Rad := by
    rintro ⟨i, hi⟩
    exact g2Rad_ne_rho i hi
  rw [g2RadSet, Set.ncard_insert_of_notMem h1 (Set.finite_range _),
    ← Nat.card_coe_set_eq, Nat.card_range_of_injective g2Rad_injective]
  simp

theorem card_rootSpan_g2Rad {F : Type} [Field F] [Finite F] :
    Nat.card (rootSpan Tag.G2 F g2RadSet) = Nat.card F ^ 5 := by
  rw [card_rootSpan g2RadSet_pos g2RadSet_closed, g2RadSet_ncard]

end CFSG.Applications.LeanEval.FiveTransitive
