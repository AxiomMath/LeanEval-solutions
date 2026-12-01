module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `200000 ≤ k < 218400` of level 2 -/
theorem chk_2_10 : chkRange 2 200000 18400 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
