module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2a

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2b

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2c

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2d

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2e

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wB2` hold -/
theorem wB2_okS : ∀ e ∈ wB2, e.okS srcWordB := by
  have h : ∀ i < 30, (wB2.getD i WEntry.dflt).okS srcWordB := by
    intro i hi
    interval_cases i
    exacts [wB2_0, wB2_1, wB2_2, wB2_3, wB2_4, wB2_5, wB2_6, wB2_7, wB2_8, wB2_9, wB2_10, wB2_11, wB2_12, wB2_13, wB2_14, wB2_15, wB2_16, wB2_17, wB2_18, wB2_19, wB2_20, wB2_21, wB2_22, wB2_23, wB2_24, wB2_25, wB2_26, wB2_27, wB2_28, wB2_29]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wB2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
