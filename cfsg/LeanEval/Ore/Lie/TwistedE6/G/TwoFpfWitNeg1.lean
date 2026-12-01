module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg1a

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg1b

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg1c

public section

namespace CFSG.LeanEval.Ore.TwoFpf

/-- all witnesses of `wNeg1` hold -/
theorem wNeg1_okS : ∀ e ∈ wNeg1, e.okS := by
  have h : ∀ i < 24, (wNeg1.getD i WEntry.dflt).okS := by
    intro i hi
    interval_cases i
    exacts [wNeg1_0, wNeg1_1, wNeg1_2, wNeg1_3, wNeg1_4, wNeg1_5, wNeg1_6, wNeg1_7, wNeg1_8, wNeg1_9, wNeg1_10, wNeg1_11, wNeg1_12, wNeg1_13, wNeg1_14, wNeg1_15, wNeg1_16, wNeg1_17, wNeg1_18, wNeg1_19, wNeg1_20, wNeg1_21, wNeg1_22, wNeg1_23]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wNeg1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.TwoFpf
