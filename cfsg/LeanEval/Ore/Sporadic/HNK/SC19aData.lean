module

public import LeanEval.Ore.Sporadic.HNK.Glue

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] def hC19a : List ℕ := [0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 3, 7, 4, 6, 6, 6, 4, 6, 4, 6, 4, 7, 4, 6, 4, 11, 11, 8, 11, 8, 10, 10, 8]
@[expose] def rC19a : List ℕ := [3, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 2, 0]
@[expose] def WC19a : List ℕ := invWl hC19a ++ rC19a ++ hC19a

theorem hhC19a : ∀ l ∈ hC19a, l < 12 := by decide +kernel
theorem hrC19a : ∀ l ∈ rC19a, l < 12 := by decide +kernel
theorem hb1C19a : wA WC19a 0 = 1 := by decide +kernel
theorem hb2C19a : wA WC19a (wA WC19a 0) = 3 := by decide +kernel

end CFSG.LeanEval.Ore.HNK
