module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_0 : ffOK 0 15625 = true := by decide +kernel

theorem ff_1 : ffOK 15625 15625 = true := by decide +kernel

theorem ff_2 : ffOK 31250 15625 = true := by decide +kernel

theorem ff_3 : ffOK 46875 15625 = true := by decide +kernel

theorem ff_4 : ffOK 62500 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
