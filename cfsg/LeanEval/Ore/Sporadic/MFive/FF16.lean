module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_80 : ffOK 1250000 15625 = true := by decide +kernel

theorem ff_81 : ffOK 1265625 15625 = true := by decide +kernel

theorem ff_82 : ffOK 1281250 15625 = true := by decide +kernel

theorem ff_83 : ffOK 1296875 15625 = true := by decide +kernel

theorem ff_84 : ffOK 1312500 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
