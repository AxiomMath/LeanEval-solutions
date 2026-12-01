module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbS2_1_0
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbS2_1_1

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def chA2_1_2 : List (ℕ × ℕ) := []

@[expose] def chA2_1_1 : List (ℕ × ℕ) := (10, H2_1_1) :: []

@[expose] def chA2_1_0 : List (ℕ × ℕ) := (350, H2_1_0) :: chA2_1_1

theorem scA2_1_2 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 1 0) chA2_1_2 360 = true := by
  decide +kernel

theorem scA2_1_1 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 1 0) chA2_1_1 350 = true := by
  unfold chA2_1_1
  rw [sweepChunks, sw2_1_1, Bool.true_and]
  exact scA2_1_2

theorem scA2_1_0 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 1 0) chA2_1_0 0 = true := by
  unfold chA2_1_0
  rw [sweepChunks, sw2_1_0, Bool.true_and]
  exact scA2_1_1

theorem sc2_1 : sweepChunks 128 3 12 idP PL 2 1 (letM2.getD 1 0) chA2_1_0 0 = true := scA2_1_0

end CFSG.LeanEval.Ore.M3B
