module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos2a

public section

namespace CFSG.LeanEval.Ore.TwoFpf

/-- all witnesses of `wPos2` hold -/
theorem wPos2_okS : ∀ e ∈ wPos2, e.okS := by
  have h : ∀ i < 9, (wPos2.getD i WEntry.dflt).okS := by
    intro i hi
    interval_cases i
    exacts [wPos2_0, wPos2_1, wPos2_2, wPos2_3, wPos2_4, wPos2_5, wPos2_6, wPos2_7, wPos2_8]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wPos2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.TwoFpf
