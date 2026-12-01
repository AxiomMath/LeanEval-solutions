module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W5
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W6
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W7
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W9
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W10
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W11
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W12
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W13
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W14
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W15
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W16
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W17
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W18
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W19
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W20
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W21
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W22
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W23
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W24
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W25
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W26
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W27
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W28
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W29
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W30
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W31
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W32
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W33
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W34
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.W35
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF3Data

public section

namespace CFSG.LeanEval.Ore.ExcResidue.F3.Cover3_7

open CFSG.LeanEval.Ore.ExcResidue.F3

@[expose] def chunks : List (List (List Nat × Wit3)) := [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, W32, W33, W34, W35]

theorem z_ok : zChk 7 S zL zD zU zi = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem bk_ok : ∀ x ∈ keysN irrBits3 7, 0 < wt x → wt x ≤ 8 → x ∈ Bk.getD (wt x - 1) [] := by
  decide +kernel

theorem chunks_ok : chunks.all (chunkOK3 7 S Si) = true := by
  simp only [chunks, List.all_cons, List.all_nil, Bool.and_true, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cover : (gen Bk 7).filter (fun L => decide (L ≠ special)) =
    chunks.flatMap (fun W => W.map Prod.fst) := by decide +kernel

theorem sound : ∀ L ∈ gen Bk 7, L = special ∨ ∃ w : Wit3, WitOK3 7 S Si L w := by
  intro L hL
  by_cases hs : L = special
  · exact Or.inl hs
  · right
    have h1 : L ∈ (gen Bk 7).filter (fun L => decide (L ≠ special)) :=
      List.mem_filter.mpr ⟨hL, by simpa using hs⟩
    rw [cover] at h1
    obtain ⟨W, hW, hLW⟩ := List.mem_flatMap.mp h1
    obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLW
    simp only at hLL
    subst hLL
    exact ⟨w, chunkOK3_sound (List.all_eq_true.mp chunks_ok W hW) hm⟩

end CFSG.LeanEval.Ore.ExcResidue.F3.Cover3_7
