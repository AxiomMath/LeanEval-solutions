module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbS2_3_0
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbS2_3_1

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def chA2_3_2 : List (ℕ × ℕ) := []

@[expose] def chA2_3_1 : List (ℕ × ℕ) := (10, H2_3_1) :: []

@[expose] def chA2_3_0 : List (ℕ × ℕ) := (350, H2_3_0) :: chA2_3_1

theorem scA2_3_2 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 3 0) chA2_3_2 360 = true := by
  decide +kernel

theorem scA2_3_1 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 3 0) chA2_3_1 350 = true := by
  unfold chA2_3_1
  rw [sweepChunks, sw2_3_1, Bool.true_and]
  exact scA2_3_2

theorem scA2_3_0 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 3 0) chA2_3_0 0 = true := by
  unfold chA2_3_0
  rw [sweepChunks, sw2_3_0, Bool.true_and]
  exact scA2_3_1

theorem sc2_3 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 3 0) chA2_3_0 0 = true := scA2_3_0

end CFSG.LeanEval.Ore.M3B
