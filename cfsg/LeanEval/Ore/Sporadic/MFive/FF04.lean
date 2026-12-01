module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_20 : ffOK 312500 15625 = true := by decide +kernel

theorem ff_21 : ffOK 328125 15625 = true := by decide +kernel

theorem ff_22 : ffOK 343750 15625 = true := by decide +kernel

theorem ff_23 : ffOK 359375 15625 = true := by decide +kernel

theorem ff_24 : ffOK 375000 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
