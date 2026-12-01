module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1a

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1b

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1c

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1d

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1e

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1f

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1g

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1h

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1i

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1j

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wA1` hold -/
theorem wA1_okS : ∀ e ∈ wA1, e.okS srcWordA := by
  have h : ∀ i < 60, (wA1.getD i WEntry.dflt).okS srcWordA := by
    intro i hi
    interval_cases i
    exacts [wA1_0, wA1_1, wA1_2, wA1_3, wA1_4, wA1_5, wA1_6, wA1_7, wA1_8, wA1_9, wA1_10, wA1_11, wA1_12, wA1_13, wA1_14, wA1_15, wA1_16, wA1_17, wA1_18, wA1_19, wA1_20, wA1_21, wA1_22, wA1_23, wA1_24, wA1_25, wA1_26, wA1_27, wA1_28, wA1_29, wA1_30, wA1_31, wA1_32, wA1_33, wA1_34, wA1_35, wA1_36, wA1_37, wA1_38, wA1_39, wA1_40, wA1_41, wA1_42, wA1_43, wA1_44, wA1_45, wA1_46, wA1_47, wA1_48, wA1_49, wA1_50, wA1_51, wA1_52, wA1_53, wA1_54, wA1_55, wA1_56, wA1_57, wA1_58, wA1_59]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wA1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
