module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Small
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Large

/-! # Type ²A (unitary) (node `pw-lie-u`): combination of `TypeU/Small` and `TypeU/Large`. -/

public section

namespace NikolovSegal.PowerWidth

theorem typeU_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => ∃ r q', i = .twistedA r q') := by
  obtain ⟨h₁, H₁⟩ := typeUsmall_powWidth q hq
  obtain ⟨h₂, H₂⟩ := typeUlarge_powWidth q hq
  obtain ⟨E, hE, H⟩ := H₁.or H₂
  refine ⟨max h₁ h₂, E, hE, fun d hd hdE => H d ?_ hdE⟩
  obtain ⟨r, q', h⟩ := hd
  by_cases hr : r ≤ 4
  · exact Or.inl ⟨r, q', h, hr⟩
  · exact Or.inr ⟨r, q', h, by omega⟩

end NikolovSegal.PowerWidth
