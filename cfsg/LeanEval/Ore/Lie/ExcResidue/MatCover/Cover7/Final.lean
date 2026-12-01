module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover7.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover7.W1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover7.W2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF2Data

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Cover7

open CFSG.LeanEval.Ore.ExcResidue

set_option maxRecDepth 1000000 in
theorem cover : coverB MatCover.irrBits 7 [W0.map Prod.fst, W1.map Prod.fst, W2.map Prod.fst] = true := by decide +kernel

theorem sound : ∀ L ∈ gen MatCover.irrBits 7, ∃ w : Wit, WitOK 7 S Si L w := by
  intro L hL
  obtain ⟨kk, hkk, hLk⟩ := coverB_sound cover hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
  rcases hkk with rfl | rfl | rfl
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok0 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok1 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok2 hm⟩

end CFSG.LeanEval.Ore.ExcResidue.Cover7
