module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeImageDimField

set_option maxSynthPendingDepth 3

/-!
# Two algebraically independent ratios `s_i / t` (from `2 ≤ trdeg k (ratioField V)`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  [Algebra k X.functionField] {E : Div X}

theorem exists_nonzero_of_trdeg (V : Submodule k (L k E))
    (h : 2 ≤ Algebra.trdeg k (ratioField V)) : ∃ t ∈ V, (t : X.functionField) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have : ratioField V = ⊥ := by
    unfold ratioField
    convert IntermediateField.adjoin_empty k X.functionField
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, b, hb, hb0, -⟩
    exact hb0 (hcon b hb)
  rw [this] at h
  have : Algebra.trdeg k (⊥ : IntermediateField k X.functionField) = 0 := by
    exact trdeg_eq_zero_iff.2 inferInstance
  rw [this] at h
  norm_num at h

theorem ratioField_eq_adjoin (V : Submodule k (L k E)) (t : L k E) (htV : t ∈ V)
    (ht : (t : X.functionField) ≠ 0) :
    ratioField V = IntermediateField.adjoin k
      {x | ∃ a ∈ V, x = (a : X.functionField) / (t : X.functionField)} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.2
    rintro x ⟨a, ha, b, hb, hb0, rfl⟩
    have e : (a : X.functionField) / b =
        ((a : X.functionField) / t) / ((b : X.functionField) / t) := by
      field_simp
    rw [e]
    refine div_mem (IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩)
      (IntermediateField.subset_adjoin k _ ⟨b, hb, rfl⟩)
  · apply IntermediateField.adjoin_le_iff.2
    rintro x ⟨a, ha, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨a, ha, t, htV, ht, rfl⟩

theorem exists_algIndep_ratios (V : Submodule k (L k E))
    (h : 2 ≤ Algebra.trdeg k (ratioField V)) :
    ∃ t ∈ V, (t : X.functionField) ≠ 0 ∧ ∃ s₁ ∈ V, ∃ s₂ ∈ V,
      AlgebraicIndependent k ![(s₁ : X.functionField) / t, (s₂ : X.functionField) / t] := by
  obtain ⟨t, htV, ht⟩ := exists_nonzero_of_trdeg V h
  rw [ratioField_eq_adjoin V t htV ht] at h
  obtain ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, hxy⟩ := exists_two_algIndep_of_trdeg _ h
  exact ⟨t, htV, ht, a, ha, b, hb, hxy⟩

end KLOS.HP647.Leaf

end
