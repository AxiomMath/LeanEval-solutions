module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `0 ≤ k < 20000` of level 3 -/
theorem chk_3_0 : chkRange 3 0 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
