module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `80000 ≤ k < 93312` of level 3 -/
theorem chk_3_4 : chkRange 3 80000 13312 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
