module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N2a

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N2b

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N2c

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T9N2_okS : ∀ e ∈ cov1T9N2, e.okS cov1Word9 := by
  have h : ∀ i < 30, (cov1T9N2.getD i WEntry.dflt).okS cov1Word9 := by
    intro i hi
    interval_cases i
    exacts [cov1T9N2_0, cov1T9N2_1, cov1T9N2_2, cov1T9N2_3, cov1T9N2_4, cov1T9N2_5, cov1T9N2_6, cov1T9N2_7, cov1T9N2_8, cov1T9N2_9, cov1T9N2_10, cov1T9N2_11, cov1T9N2_12, cov1T9N2_13, cov1T9N2_14, cov1T9N2_15, cov1T9N2_16, cov1T9N2_17, cov1T9N2_18, cov1T9N2_19, cov1T9N2_20, cov1T9N2_21, cov1T9N2_22, cov1T9N2_23, cov1T9N2_24, cov1T9N2_25, cov1T9N2_26, cov1T9N2_27, cov1T9N2_28, cov1T9N2_29]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T9N2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
