module

public import LeanEval.Ore.Sporadic.HNK.Glue

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] def hC15b : List ℕ := [3, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 7, 4, 7, 4, 6, 4, 6, 6, 4, 7, 7, 7, 4, 8, 10, 10, 8]
@[expose] def rC15b : List ℕ := [3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def WC15b : List ℕ := invWl hC15b ++ rC15b ++ hC15b

theorem hhC15b : ∀ l ∈ hC15b, l < 12 := by decide +kernel
theorem hrC15b : ∀ l ∈ rC15b, l < 12 := by decide +kernel
theorem hb1C15b : wA WC15b 0 = 1 := by decide +kernel
theorem hb2C15b : wA WC15b (wA WC15b 0) = 3 := by decide +kernel

end CFSG.LeanEval.Ore.HNK
