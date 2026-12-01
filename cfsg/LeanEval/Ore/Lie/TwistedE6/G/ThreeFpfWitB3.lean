module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB3a

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wB3` hold -/
theorem wB3_okS : ∀ e ∈ wB3, e.okS srcWordB := by
  have h : ∀ i < 4, (wB3.getD i WEntry.dflt).okS srcWordB := by
    intro i hi
    interval_cases i
    exacts [wB3_0, wB3_1, wB3_2, wB3_3]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wB3] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
