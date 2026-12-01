module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_95 : ffOK 1484375 15625 = true := by decide +kernel

theorem ff_96 : ffOK 1500000 15625 = true := by decide +kernel

theorem ff_97 : ffOK 1515625 15625 = true := by decide +kernel

theorem ff_98 : ffOK 1531250 15625 = true := by decide +kernel

theorem ff_99 : ffOK 1546875 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
