module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `200000 ≤ k < 220000` of level 1 -/
theorem chk_1_10 : chkRange 1 200000 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
