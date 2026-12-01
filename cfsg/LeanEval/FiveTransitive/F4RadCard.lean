module

public import LeanEval.FiveTransitive.F4RadK

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The root set of the radical: `ρ` together with the four roots `…`. -/
@[expose] def f4RadSet : Set (Fin Tag.F4.rank → ℤ) := insert f4Rho (Set.range f4Rad)

theorem f4RadSet_closed : ∀ α ∈ f4RadSet, ∀ β ∈ f4RadSet, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    IsRoot .F4 (a • α + b • β) → a • α + b • β ∈ f4RadSet := by
  intro α hα β hβ a b ha hb h
  rcases hα with rfl | ⟨i, rfl⟩ <;> rcases hβ with rfl | ⟨j, rfl⟩
  · exact (f4_comb_rho_rho ha hb h).elim
  · exact (f4_comb_rho' ha hb h).elim
  · exact (f4_comb_rho ha hb h).elim
  · obtain ⟨rfl, rfl, rfl⟩ := f4_comb_root ha hb h
    simp only [one_smul]
    rw [f4Rad_add_par]
    exact Or.inl rfl

theorem f4RadSet_pos : ∀ α ∈ f4RadSet, IsRoot .F4 α ∧ 0 < height α := by
  rintro α (rfl | ⟨i, rfl⟩)
  · refine ⟨isRoot_f4Rho, ?_⟩
    change 0 < ∑ j : Fin 4, F4Aux.f4Rho j
    simp [Fin.sum_univ_four, F4Aux.f4Rho]
  · refine ⟨isRoot_f4Rad i, ?_⟩
    change 0 < ∑ j : Fin 4, F4Aux.f4Rad i j
    rw [Fin.sum_univ_four]
    have := F4Aux.f4Rad_zero i
    have h1 := F4Aux.f4Rad_nonneg i 1
    have h2 := F4Aux.f4Rad_nonneg i 2
    have h3 := F4Aux.f4Rad_nonneg i 3
    omega

theorem f4RadSet_ncard : f4RadSet.ncard = 15 := by
  have h1 : f4Rho ∉ Set.range f4Rad := by
    rintro ⟨i, hi⟩
    exact f4Rad_ne_rho i hi
  rw [f4RadSet, Set.ncard_insert_of_notMem h1 (Set.finite_range _),
    ← Nat.card_coe_set_eq, Nat.card_range_of_injective f4Rad_injective]
  simp

theorem card_rootSpan_f4Rad {F : Type} [Field F] [Finite F] :
    Nat.card (rootSpan Tag.F4 F f4RadSet) = Nat.card F ^ 15 := by
  rw [card_rootSpan f4RadSet_pos f4RadSet_closed, f4RadSet_ncard]

end CFSG.Applications.LeanEval.FiveTransitive
