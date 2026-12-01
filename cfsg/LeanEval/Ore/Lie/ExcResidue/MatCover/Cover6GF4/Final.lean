module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W5
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W6
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W7
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W9
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W10
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W11
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W12
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4.W13
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Ok

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Cover6GF4

open CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.MatCover4

set_option maxRecDepth 1000000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cover : coverB4 irrBits4 6 [W0.map Prod.fst, W1.map Prod.fst, W2.map Prod.fst, W3.map Prod.fst, W4.map Prod.fst, W5.map Prod.fst, W6.map Prod.fst, W7.map Prod.fst, W8.map Prod.fst, W9.map Prod.fst, W10.map Prod.fst, W11.map Prod.fst, W12.map Prod.fst, W13.map Prod.fst] = true := by decide +kernel

theorem sound : ∀ L ∈ gen4 irrBits4 6, detKey L = 1 → ∃ w : Wit4, WitOK4 6 S L w := by
  intro L hL hd
  obtain ⟨kk, hkk, hLk⟩ := coverB4_sound cover hL hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
  rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok0 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok1 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok2 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok3 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok4 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok5 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok6 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok7 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok8 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok9 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok10 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok11 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok12 hm⟩
  · obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK4_sound ok13 hm⟩

end CFSG.LeanEval.Ore.ExcResidue.Cover6GF4
