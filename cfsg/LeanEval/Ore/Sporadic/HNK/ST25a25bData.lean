module

public import LeanEval.Ore.Sporadic.HNK.Glue

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] def hT25a25b : List ℕ := [2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 3, 4, 7, 4, 7, 7, 7, 4, 7, 4, 6, 4, 6, 6, 4, 7, 7, 11, 8, 11, 11, 11, 11, 11, 8]
@[expose] def r1T25a25b : List ℕ := [3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def r2T25a25b : List ℕ := [3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def W1T25a25b : List ℕ := invWl hT25a25b ++ r1T25a25b ++ hT25a25b
@[expose] def W2T25a25b : List ℕ := invWl hT25a25b ++ r2T25a25b ++ hT25a25b

theorem hhT25a25b : ∀ l ∈ hT25a25b, l < 12 := by decide +kernel
theorem hr1T25a25b : ∀ l ∈ r1T25a25b, l < 12 := by decide +kernel
theorem hr2T25a25b : ∀ l ∈ r2T25a25b, l < 12 := by decide +kernel
theorem hb1T25a25b : wA W1T25a25b 0 = 1 := by decide +kernel
theorem hb2T25a25b : wA W1T25a25b (wA W1T25a25b 0) = 3 := by decide +kernel

end CFSG.LeanEval.Ore.HNK
