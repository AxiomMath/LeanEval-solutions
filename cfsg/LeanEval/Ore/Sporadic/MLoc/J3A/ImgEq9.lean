module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg9

/-!
# J3A: image word check, block 9

`wcodeL_img9`: the `wcodeL`-code of the word `imgW 9` is `RB (9 + 1)`, extracted from the kernel-checked certificate `okImg_9` (`CkImg9`).  Together the eleven blocks give `kmJ k = wordElt (imgW k)` (see `Main3a`/`Main3`).
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- Block 9 of the image-word check. -/
theorem wcodeL_img9 : wcodeL LC (imgW.getD 9 []) = RB (9 + 1) := by
  have h := okImg_9
  unfold okImg at h
  exact Nat.eq_of_beq_eq_true h

end CFSG.LeanEval.Ore.J3A
