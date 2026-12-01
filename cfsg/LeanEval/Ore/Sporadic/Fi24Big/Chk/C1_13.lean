module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `260000 ≤ k < 275264` of level 1 -/
theorem chk_1_13 : chkRange 1 260000 15264 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
