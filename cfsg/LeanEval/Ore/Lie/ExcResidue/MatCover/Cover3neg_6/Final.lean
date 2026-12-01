module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W5
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W6
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W7
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W9
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W10
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W11
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.W12
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF3Data

public section

namespace CFSG.LeanEval.Ore.ExcResidue.F3.Cover3neg_6

open CFSG.LeanEval.Ore.ExcResidue.F3

@[expose] def chunks : List (List (List Nat × Wit3)) := [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12]

theorem z_ok : zChk 6 S zL zD zU zi = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem bk_ok : ∀ x ∈ keysN irrBits3 6, 0 < wt x → wt x ≤ 8 → x ∈ Bk.getD (wt x - 1) [] := by
  decide +kernel

theorem chunks_ok : chunks.all (chunkOK3neg 6 S Si) = true := by
  simp only [chunks, List.all_cons, List.all_nil, Bool.and_true, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cover : (gen Bk 6).filter (fun L => decide (L ≠ special)) =
    chunks.flatMap (fun W => W.map Prod.fst) := by decide +kernel

theorem sound : ∀ L ∈ gen Bk 6, L = special ∨ ∃ w : Wit3, WitOK3 6 S Si L w ∧ w.pos = false := by
  intro L hL
  by_cases hs : L = special
  · exact Or.inl hs
  · right
    have h1 : L ∈ (gen Bk 6).filter (fun L => decide (L ≠ special)) :=
      List.mem_filter.mpr ⟨hL, by simpa using hs⟩
    rw [cover] at h1
    obtain ⟨W, hW, hLW⟩ := List.mem_flatMap.mp h1
    obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLW
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK3neg_sound (List.all_eq_true.mp chunks_ok W hW) hm⟩

end CFSG.LeanEval.Ore.ExcResidue.F3.Cover3neg_6
