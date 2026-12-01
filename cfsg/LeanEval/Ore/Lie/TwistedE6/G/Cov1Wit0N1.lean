module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1a

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1b

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1c

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1d

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1e

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T0N1_okS : ∀ e ∈ cov1T0N1, e.okS cov1Word0 := by
  have h : ∀ i < 60, (cov1T0N1.getD i WEntry.dflt).okS cov1Word0 := by
    intro i hi
    interval_cases i
    exacts [cov1T0N1_0, cov1T0N1_1, cov1T0N1_2, cov1T0N1_3, cov1T0N1_4, cov1T0N1_5, cov1T0N1_6, cov1T0N1_7, cov1T0N1_8, cov1T0N1_9, cov1T0N1_10, cov1T0N1_11, cov1T0N1_12, cov1T0N1_13, cov1T0N1_14, cov1T0N1_15, cov1T0N1_16, cov1T0N1_17, cov1T0N1_18, cov1T0N1_19, cov1T0N1_20, cov1T0N1_21, cov1T0N1_22, cov1T0N1_23, cov1T0N1_24, cov1T0N1_25, cov1T0N1_26, cov1T0N1_27, cov1T0N1_28, cov1T0N1_29, cov1T0N1_30, cov1T0N1_31, cov1T0N1_32, cov1T0N1_33, cov1T0N1_34, cov1T0N1_35, cov1T0N1_36, cov1T0N1_37, cov1T0N1_38, cov1T0N1_39, cov1T0N1_40, cov1T0N1_41, cov1T0N1_42, cov1T0N1_43, cov1T0N1_44, cov1T0N1_45, cov1T0N1_46, cov1T0N1_47, cov1T0N1_48, cov1T0N1_49, cov1T0N1_50, cov1T0N1_51, cov1T0N1_52, cov1T0N1_53, cov1T0N1_54, cov1T0N1_55, cov1T0N1_56, cov1T0N1_57, cov1T0N1_58, cov1T0N1_59]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T0N1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
