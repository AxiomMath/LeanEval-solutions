module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `180000 ≤ k < 200000` of level 0 -/
theorem chk_0_9 : chkRange 0 180000 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
