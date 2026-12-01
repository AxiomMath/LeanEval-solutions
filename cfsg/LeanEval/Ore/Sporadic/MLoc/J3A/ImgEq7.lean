module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg7

/-!
# J3A: image word check, block 7

`wcodeL_img7`: the `wcodeL`-code of the word `imgW 7` is `RB (7 + 1)`, extracted from the kernel-checked certificate `okImg_7` (`CkImg7`).  Together the eleven blocks give `kmJ k = wordElt (imgW k)` (see `Main3a`/`Main3`).
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- Block 7 of the image-word check. -/
theorem wcodeL_img7 : wcodeL LC (imgW.getD 7 []) = RB (7 + 1) := by
  have h := okImg_7
  unfold okImg at h
  exact Nat.eq_of_beq_eq_true h

end CFSG.LeanEval.Ore.J3A
