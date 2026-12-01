module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000 in
/-- local checks of the nodes `300000 ≤ k < 306936` of level 0 -/
theorem chk_0_15 : chkRange 0 300000 6936 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
