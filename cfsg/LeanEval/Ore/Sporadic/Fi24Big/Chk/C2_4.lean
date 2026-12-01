module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `80000 ≤ k < 100000` of level 2 -/
theorem chk_2_4 : chkRange 2 80000 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
