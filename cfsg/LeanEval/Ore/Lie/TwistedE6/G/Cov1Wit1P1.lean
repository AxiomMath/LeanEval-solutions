module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1a

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1b

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1c

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1d

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1e

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T1P1_okS : ∀ e ∈ cov1T1P1, e.okS cov1Word1 := by
  have h : ∀ i < 60, (cov1T1P1.getD i WEntry.dflt).okS cov1Word1 := by
    intro i hi
    interval_cases i
    exacts [cov1T1P1_0, cov1T1P1_1, cov1T1P1_2, cov1T1P1_3, cov1T1P1_4, cov1T1P1_5, cov1T1P1_6, cov1T1P1_7, cov1T1P1_8, cov1T1P1_9, cov1T1P1_10, cov1T1P1_11, cov1T1P1_12, cov1T1P1_13, cov1T1P1_14, cov1T1P1_15, cov1T1P1_16, cov1T1P1_17, cov1T1P1_18, cov1T1P1_19, cov1T1P1_20, cov1T1P1_21, cov1T1P1_22, cov1T1P1_23, cov1T1P1_24, cov1T1P1_25, cov1T1P1_26, cov1T1P1_27, cov1T1P1_28, cov1T1P1_29, cov1T1P1_30, cov1T1P1_31, cov1T1P1_32, cov1T1P1_33, cov1T1P1_34, cov1T1P1_35, cov1T1P1_36, cov1T1P1_37, cov1T1P1_38, cov1T1P1_39, cov1T1P1_40, cov1T1P1_41, cov1T1P1_42, cov1T1P1_43, cov1T1P1_44, cov1T1P1_45, cov1T1P1_46, cov1T1P1_47, cov1T1P1_48, cov1T1P1_49, cov1T1P1_50, cov1T1P1_51, cov1T1P1_52, cov1T1P1_53, cov1T1P1_54, cov1T1P1_55, cov1T1P1_56, cov1T1P1_57, cov1T1P1_58, cov1T1P1_59]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T1P1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
