module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `0 ≤ k < 3` of level 5 -/
theorem chk_5_0 : chkRange 5 0 3 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
