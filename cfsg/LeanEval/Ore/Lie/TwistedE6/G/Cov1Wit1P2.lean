module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P2a

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P2b

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P2c

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T1P2_okS : ∀ e ∈ cov1T1P2, e.okS cov1Word1 := by
  have h : ∀ i < 30, (cov1T1P2.getD i WEntry.dflt).okS cov1Word1 := by
    intro i hi
    interval_cases i
    exacts [cov1T1P2_0, cov1T1P2_1, cov1T1P2_2, cov1T1P2_3, cov1T1P2_4, cov1T1P2_5, cov1T1P2_6, cov1T1P2_7, cov1T1P2_8, cov1T1P2_9, cov1T1P2_10, cov1T1P2_11, cov1T1P2_12, cov1T1P2_13, cov1T1P2_14, cov1T1P2_15, cov1T1P2_16, cov1T1P2_17, cov1T1P2_18, cov1T1P2_19, cov1T1P2_20, cov1T1P2_21, cov1T1P2_22, cov1T1P2_23, cov1T1P2_24, cov1T1P2_25, cov1T1P2_26, cov1T1P2_27, cov1T1P2_28, cov1T1P2_29]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T1P2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
