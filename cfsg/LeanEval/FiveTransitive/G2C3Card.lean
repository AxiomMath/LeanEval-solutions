module

public import LeanEval.FiveTransitive.G2C3Inst
public import LeanEval.FiveTransitive.G2RadCard

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace G2C3

variable {F : Type} [Field F] [CharP F 3] [Fintype F]

theorem X_mem_Ez (i : Fin 4) (c : F) : (g2HD F).X i c ∈ (g2HD F).Ez := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact HD.X0_mem c
  · exact (g2HD F).Az_le_Ez (HD.X1_mem c)
  · exact (g2HD F).Az_le_Ez (HD.X2_mem c)
  · exact HD.X3_mem c

theorem coe_X (i : Fin 4) (c : F) :
    (((g2HD F).X i c : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = pinnedX Tag.G2 F (g2Rad i) c := rfl

theorem coe_Zc (c : F) :
    (((g2HD F).Zc c : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = pinnedX Tag.G2 F g2Rho c := rfl

theorem Ez_map_eq : (g2HD F).Ez.map (adjointGroup Tag.G2 F).subtype = rootSpan Tag.G2 F g2RadSet := by
  rw [rootSpan_eq_closure]
  apply le_antisymm
  · rintro _ ⟨e, ⟨p, rfl⟩, rfl⟩
    show ((g2HD F).ι p : ModGL Tag.G2 F) ∈ _
    rw [HD.ι_pair]
    have hX : ∀ i c, ((g2HD F).X i c : ModGL Tag.G2 F) ∈ Subgroup.closure
        {g | ∃ α ∈ g2RadSet, ∃ c, pinnedX Tag.G2 F α c = g} := fun i c =>
      Subgroup.subset_closure ⟨g2Rad i, Or.inr ⟨i, rfl⟩, c, rfl⟩
    have hZ : ∀ c, ((g2HD F).Zc c : ModGL Tag.G2 F) ∈ Subgroup.closure
        {g | ∃ α ∈ g2RadSet, ∃ c, pinnedX Tag.G2 F α c = g} := fun c =>
      Subgroup.subset_closure ⟨g2Rho, Or.inl rfl, c, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hX 0 _) (hX 3 _)) (hZ _))
      (Subgroup.mul_mem _ (hX 1 _) (hX 2 _))
  · rw [Subgroup.closure_le]
    rintro _ ⟨α, hα | ⟨i, rfl⟩, c, rfl⟩
    · subst hα
      exact ⟨(g2HD F).Zc c, (g2HD F).Zz_le_Ez ⟨Multiplicative.ofAdd c, rfl⟩, rfl⟩
    · exact ⟨(g2HD F).X i c, X_mem_Ez i c, rfl⟩

theorem card_Ez : Nat.card (g2HD F).Ez = Fintype.card F ^ 5 := by
  have h1 : Nat.card ((g2HD F).Ez.map (adjointGroup Tag.G2 F).subtype) = Nat.card (g2HD F).Ez :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
  rw [Ez_map_eq] at h1
  rw [← h1, card_rootSpan_g2Rad, Nat.card_eq_fintype_card]

end G2C3

end CFSG.Applications.LeanEval.FiveTransitive
