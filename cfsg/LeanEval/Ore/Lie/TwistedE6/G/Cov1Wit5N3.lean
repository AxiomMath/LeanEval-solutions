module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit5N3a

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

theorem cov1T5N3_okS : ∀ e ∈ cov1T5N3, e.okS cov1Word5 := by
  have h : ∀ i < 4, (cov1T5N3.getD i WEntry.dflt).okS cov1Word5 := by
    intro i hi
    interval_cases i
    exacts [cov1T5N3_0, cov1T5N3_1, cov1T5N3_2, cov1T5N3_3]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have := h i (by simpa [cov1T5N3] using hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

end CFSG.LeanEval.Ore.ThreeFpf
