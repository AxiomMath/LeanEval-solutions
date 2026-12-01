module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg2a

public section

namespace CFSG.LeanEval.Ore.TwoFpf

/-- all witnesses of `wNeg2` hold -/
theorem wNeg2_okS : ∀ e ∈ wNeg2, e.okS := by
  have h : ∀ i < 9, (wNeg2.getD i WEntry.dflt).okS := by
    intro i hi
    interval_cases i
    exacts [wNeg2_0, wNeg2_1, wNeg2_2, wNeg2_3, wNeg2_4, wNeg2_5, wNeg2_6, wNeg2_7, wNeg2_8]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wNeg2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.TwoFpf
