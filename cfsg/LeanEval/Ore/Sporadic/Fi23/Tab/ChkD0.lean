module

public import LeanEval.Ore.Sporadic.Fi23.Tab.Defs

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Fi23Tab

theorem chkD_0 : chkD 0 4096 = true := by decide +kernel
theorem chkD_1 : chkD 4096 4096 = true := by decide +kernel
theorem chkD_2 : chkD 8192 4096 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23Tab

end
