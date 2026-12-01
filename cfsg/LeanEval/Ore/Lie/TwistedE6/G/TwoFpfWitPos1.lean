module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos1a

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos1b

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos1c

public section

namespace CFSG.LeanEval.Ore.TwoFpf

/-- all witnesses of `wPos1` hold -/
theorem wPos1_okS : ∀ e ∈ wPos1, e.okS := by
  have h : ∀ i < 24, (wPos1.getD i WEntry.dflt).okS := by
    intro i hi
    interval_cases i
    exacts [wPos1_0, wPos1_1, wPos1_2, wPos1_3, wPos1_4, wPos1_5, wPos1_6, wPos1_7, wPos1_8, wPos1_9, wPos1_10, wPos1_11, wPos1_12, wPos1_13, wPos1_14, wPos1_15, wPos1_16, wPos1_17, wPos1_18, wPos1_19, wPos1_20, wPos1_21, wPos1_22, wPos1_23]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wPos1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.TwoFpf
