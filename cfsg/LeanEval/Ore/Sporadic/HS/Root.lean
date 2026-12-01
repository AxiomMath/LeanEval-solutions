module

public import LeanEval.Ore.Sporadic.HS.Search

/-! # HS: root count of the search tree

Defines `rootCnt` (sum over the first-level nodes of the pruned search tree) and `chunkL`, the splitting used to distribute the enumeration over chunks.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class



@[expose] def rootCnt (prs : List (ℕ × ℕ)) (l : List TE) : ℕ :=
  (l.map fun e => if pruneC prs [e] then cntC ELS (pruneC prs) 2 [e] else 0).sum

theorem cnt_root (prs : List (ℕ × ℕ)) : cntC ELS (pruneC prs) 3 [] = rootCnt prs ELS0 := by
  rw [cntC, rootCnt]
  rfl

@[expose] def chunkL (l : List TE) (m i : ℕ) : List TE := (l.drop (m * i)).take m


end CFSG.LeanEval.Ore.HS
