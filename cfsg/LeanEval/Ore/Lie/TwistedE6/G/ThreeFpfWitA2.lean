module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2a

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2b

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2c

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2d

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2e

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wA2` hold -/
theorem wA2_okS : ∀ e ∈ wA2, e.okS srcWordA := by
  have h : ∀ i < 30, (wA2.getD i WEntry.dflt).okS srcWordA := by
    intro i hi
    interval_cases i
    exacts [wA2_0, wA2_1, wA2_2, wA2_3, wA2_4, wA2_5, wA2_6, wA2_7, wA2_8, wA2_9, wA2_10, wA2_11, wA2_12, wA2_13, wA2_14, wA2_15, wA2_16, wA2_17, wA2_18, wA2_19, wA2_20, wA2_21, wA2_22, wA2_23, wA2_24, wA2_25, wA2_26, wA2_27, wA2_28, wA2_29]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wA2] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
