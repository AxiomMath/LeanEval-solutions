module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `0 ≤ k < 243` of level 4 -/
theorem chk_4_0 : chkRange 4 0 243 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
