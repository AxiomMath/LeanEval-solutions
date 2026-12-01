module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W5
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.W6
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF2Data

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Cover8

open CFSG.LeanEval.Ore.ExcResidue

set_option maxRecDepth 1000000 in
theorem cover : coverB MatCover.irrBits 8 [W0.map Prod.fst, W1.map Prod.fst, W2.map Prod.fst, W3.map Prod.fst, W4.map Prod.fst, W5.map Prod.fst, W6.map Prod.fst] = true := by decide +kernel

theorem sound : ∀ L ∈ gen MatCover.irrBits 8, ∃ w : Wit, WitOK 8 S Si L w := by
  intro L hL
  obtain ⟨kk, hkk, hLk⟩ := coverB_sound cover hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
  rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok3 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok4 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok5 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK_sound ok6 hm⟩

end CFSG.LeanEval.Ore.ExcResidue.Cover8
