module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeE
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Torus

/-! # Types F4, G2 (node `pw-lie-fg`; see `tasks/pw-lie-fg.md`) -/

public noncomputable section

namespace NikolovSegal.PowerWidth

open CFSG.Blueprint.Chevalley TauCeti NikolovSegal.Quasisimple.LargeField.FG

theorem typeFG_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ q', i = .F4 q') ∨ (∃ q', i = .G2 q')) := by
  obtain ⟨B4, hB4⟩ := fg_torus_cartan Tag.F4 (Or.inl rfl)
  obtain ⟨B2, hB2⟩ := fg_torus_cartan Tag.G2 (Or.inr rfl)
  obtain ⟨N4, K4, h4⟩ := powWidth_adjoint_of_cartan q hq Tag.F4 1 one_pos (by norm_num) B4 hB4
  obtain ⟨N2, K2, h2⟩ := powWidth_adjoint_of_cartan q hq Tag.G2 1 one_pos (by norm_num) B2 hB2
  set K₀ := max K4 K2 with hK₀
  have hfin := Quasisimple.LieOut.finite_primePower K₀
  refine ⟨max N4 N2,
    ((fun q' => LieTypeIndex.F4 q') '' {q' | q'.card ≤ K₀}) ∪
      ((fun q' => LieTypeIndex.G2 q') '' {q' | q'.card ≤ K₀}),
    (hfin.image _).union (hfin.image _), ?_⟩
  intro d hd hdE
  obtain ⟨t, K, _, _, hcard, ⟨e⟩⟩ := fg_bridge d hd
  have hK : K₀ < Nat.card K := by
    by_contra hle
    push Not at hle
    apply hdE
    rw [hcard] at hle
    rcases hd with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_F4]
      exact Or.inl ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_G2]
      exact Or.inr ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩
  refine PowWidthLE.of_mulEquiv e.symm ?_
  cases t
  · exact (h2 K (lt_of_le_of_lt (le_max_right _ _) hK)).mono (le_max_right _ _)
  · exact (h4 K (lt_of_le_of_lt (le_max_left _ _) hK)).mono (le_max_left _ _)

end NikolovSegal.PowerWidth
