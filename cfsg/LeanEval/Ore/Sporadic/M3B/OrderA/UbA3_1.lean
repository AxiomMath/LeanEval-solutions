module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbS3_1_0

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def chA3_1_1 : List (ℕ × ℕ) := []

@[expose] def chA3_1_0 : List (ℕ × ℕ) := (3, H3_1_0) :: []

theorem scA3_1_1 : sweepChunks 128 3 12 idP PL 3 0 (letM3.getD 1 0) chA3_1_1 3 = true := by
  decide +kernel

theorem scA3_1_0 : sweepChunks 128 3 12 idP PL 3 0 (letM3.getD 1 0) chA3_1_0 0 = true := by
  unfold chA3_1_0
  rw [sweepChunks, sw3_1_0, Bool.true_and]
  exact scA3_1_1

theorem sc3_1 : sweepChunks 128 3 12 idP PL 3 0 (letM3.getD 1 0) chA3_1_0 0 = true := scA3_1_0

end CFSG.LeanEval.Ore.M3B
