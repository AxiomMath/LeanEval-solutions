module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover5.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF2Data

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Cover5

open CFSG.LeanEval.Ore.ExcResidue

set_option maxRecDepth 1000000 in
theorem cover : coverB MatCover.irrBits 5 [W0.map Prod.fst] = true := by decide +kernel

theorem sound : ∀ L ∈ gen MatCover.irrBits 5, ∃ w : Wit, WitOK 5 S Si L w := by
  intro L hL
  obtain ⟨kk, hkk, hLk⟩ := coverB_sound cover hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
  rcases hkk with rfl
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok0 hm⟩

end CFSG.LeanEval.Ore.ExcResidue.Q2Cover5
