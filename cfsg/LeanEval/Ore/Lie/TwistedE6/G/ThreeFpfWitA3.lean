module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA3a

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- all witnesses of `wA3` hold -/
theorem wA3_okS : ∀ e ∈ wA3, e.okS srcWordA := by
  have h : ∀ i < 4, (wA3.getD i WEntry.dflt).okS srcWordA := by
    intro i hi
    interval_cases i
    exacts [wA3_0, wA3_1, wA3_2, wA3_3]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [wA3] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
