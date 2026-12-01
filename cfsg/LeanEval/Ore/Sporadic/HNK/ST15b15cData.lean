module

public import LeanEval.Ore.Sporadic.HNK.Glue

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] def hT15b15c : List ℕ := [0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 7, 7, 4, 7, 7, 7, 4, 6, 6, 4, 7, 7, 7, 4, 7, 7, 7, 4, 6, 4, 11, 11, 8, 11, 8, 10, 8, 11, 8]
@[expose] def r1T15b15c : List ℕ := [3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def r2T15b15c : List ℕ := [3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def W1T15b15c : List ℕ := invWl hT15b15c ++ r1T15b15c ++ hT15b15c
@[expose] def W2T15b15c : List ℕ := invWl hT15b15c ++ r2T15b15c ++ hT15b15c

theorem hhT15b15c : ∀ l ∈ hT15b15c, l < 12 := by decide +kernel
theorem hr1T15b15c : ∀ l ∈ r1T15b15c, l < 12 := by decide +kernel
theorem hr2T15b15c : ∀ l ∈ r2T15b15c, l < 12 := by decide +kernel
theorem hb1T15b15c : wA W1T15b15c 0 = 1 := by decide +kernel
theorem hb2T15b15c : wA W1T15b15c (wA W1T15b15c 0) = 3 := by decide +kernel

end CFSG.LeanEval.Ore.HNK
