module

public import LeanEval.Ore.Sporadic.Fi23.Tab.Defs

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Fi23Tab

theorem chkD_3 : chkD 12288 4096 = true := by decide +kernel
theorem chkD_4 : chkD 16384 4096 = true := by decide +kernel
theorem chkD_5 : chkD 20480 4096 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23Tab

end
