module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg2

/-!
# J3A: image word check, block 2

`wcodeL_img2`: the `wcodeL`-code of the word `imgW 2` is `RB (2 + 1)`, extracted from the kernel-checked certificate `okImg_2` (`CkImg2`).  Together the eleven blocks give `kmJ k = wordElt (imgW k)` (see `Main3a`/`Main3`).
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- Block 2 of the image-word check. -/
theorem wcodeL_img2 : wcodeL LC (imgW.getD 2 []) = RB (2 + 1) := by
  have h := okImg_2
  unfold okImg at h
  exact Nat.eq_of_beq_eq_true h

end CFSG.LeanEval.Ore.J3A
