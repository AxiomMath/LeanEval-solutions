module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg1

/-!
# J3A: image word check, block 1

`wcodeL_img1`: the `wcodeL`-code of the word `imgW 1` is `RB (1 + 1)`, extracted from the kernel-checked certificate `okImg_1` (`CkImg1`).  Together the eleven blocks give `kmJ k = wordElt (imgW k)` (see `Main3a`/`Main3`).
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- Block 1 of the image-word check. -/
theorem wcodeL_img1 : wcodeL LC (imgW.getD 1 []) = RB (1 + 1) := by
  have h := okImg_1
  unfold okImg at h
  exact Nat.eq_of_beq_eq_true h

end CFSG.LeanEval.Ore.J3A
