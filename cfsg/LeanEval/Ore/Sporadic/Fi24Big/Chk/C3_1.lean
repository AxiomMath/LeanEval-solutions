module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `20000 ≤ k < 40000` of level 3 -/
theorem chk_3_1 : chkRange 3 20000 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
