module

public import LeanEval.Ore.Sporadic.HNK.Glue

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

@[expose] def hC25a : List ℕ := [3, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 7, 7, 4, 6, 4, 7, 4, 7, 4, 6, 6, 4, 7, 7, 4, 6, 6, 6, 4, 11, 8, 11, 11, 11, 8, 11, 8, 11]
@[expose] def rC25a : List ℕ := [3, 0, 2, 0, 2, 0, 2, 0, 2, 0]
@[expose] def WC25a : List ℕ := invWl hC25a ++ rC25a ++ hC25a

theorem hhC25a : ∀ l ∈ hC25a, l < 12 := by decide +kernel
theorem hrC25a : ∀ l ∈ rC25a, l < 12 := by decide +kernel
theorem hb1C25a : wA WC25a 0 = 1 := by decide +kernel
theorem hb2C25a : wA WC25a (wA WC25a 0) = 3 := by decide +kernel

end CFSG.LeanEval.Ore.HNK
