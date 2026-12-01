module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_100 : ffOK 1562500 15625 = true := by decide +kernel

theorem ff_101 : ffOK 1578125 15625 = true := by decide +kernel

theorem ff_102 : ffOK 1593750 15625 = true := by decide +kernel

theorem ff_103 : ffOK 1609375 15625 = true := by decide +kernel

theorem ff_104 : ffOK 1625000 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
