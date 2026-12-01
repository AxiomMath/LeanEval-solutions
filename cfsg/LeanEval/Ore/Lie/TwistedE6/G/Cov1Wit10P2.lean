module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P2a

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P2b

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P2c

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T10P2_okS : ∀ e ∈ cov1T10P2, e.okS cov1Word10 := by
  have h : ∀ i < 30, (cov1T10P2.getD i WEntry.dflt).okS cov1Word10 := by
    intro i hi
    interval_cases i
    exacts [cov1T10P2_0, cov1T10P2_1, cov1T10P2_2, cov1T10P2_3, cov1T10P2_4, cov1T10P2_5, cov1T10P2_6, cov1T10P2_7, cov1T10P2_8, cov1T10P2_9, cov1T10P2_10, cov1T10P2_11, cov1T10P2_12, cov1T10P2_13, cov1T10P2_14, cov1T10P2_15, cov1T10P2_16, cov1T10P2_17, cov1T10P2_18, cov1T10P2_19, cov1T10P2_20, cov1T10P2_21, cov1T10P2_22, cov1T10P2_23, cov1T10P2_24, cov1T10P2_25, cov1T10P2_26, cov1T10P2_27, cov1T10P2_28, cov1T10P2_29]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T10P2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
