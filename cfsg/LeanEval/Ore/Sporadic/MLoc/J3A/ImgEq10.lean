module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg10

/-!
# J3A: image word check, block 10

`wcodeL_img10`: the `wcodeL`-code of the word `imgW 10` is `RB (10 + 1)`, extracted from the kernel-checked certificate `okImg_10` (`CkImg10`).  Together the eleven blocks give `kmJ k = wordElt (imgW k)` (see `Main3a`/`Main3`).
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- Block 10 of the image-word check. -/
theorem wcodeL_img10 : wcodeL LC (imgW.getD 10 []) = RB (10 + 1) := by
  have h := okImg_10
  unfold okImg at h
  exact Nat.eq_of_beq_eq_true h

end CFSG.LeanEval.Ore.J3A
