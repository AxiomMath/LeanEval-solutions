module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1a

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1b

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1c

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1d

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1e

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1f

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1g

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1h

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1i

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1j

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wB1` hold -/
theorem wB1_okS : ∀ e ∈ wB1, e.okS srcWordB := by
  have h : ∀ i < 60, (wB1.getD i WEntry.dflt).okS srcWordB := by
    intro i hi
    interval_cases i
    exacts [wB1_0, wB1_1, wB1_2, wB1_3, wB1_4, wB1_5, wB1_6, wB1_7, wB1_8, wB1_9, wB1_10, wB1_11, wB1_12, wB1_13, wB1_14, wB1_15, wB1_16, wB1_17, wB1_18, wB1_19, wB1_20, wB1_21, wB1_22, wB1_23, wB1_24, wB1_25, wB1_26, wB1_27, wB1_28, wB1_29, wB1_30, wB1_31, wB1_32, wB1_33, wB1_34, wB1_35, wB1_36, wB1_37, wB1_38, wB1_39, wB1_40, wB1_41, wB1_42, wB1_43, wB1_44, wB1_45, wB1_46, wB1_47, wB1_48, wB1_49, wB1_50, wB1_51, wB1_52, wB1_53, wB1_54, wB1_55, wB1_56, wB1_57, wB1_58, wB1_59]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wB1] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
