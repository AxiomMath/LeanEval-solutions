module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_15 : ffOK 234375 15625 = true := by decide +kernel

theorem ff_16 : ffOK 250000 15625 = true := by decide +kernel

theorem ff_17 : ffOK 265625 15625 = true := by decide +kernel

theorem ff_18 : ffOK 281250 15625 = true := by decide +kernel

theorem ff_19 : ffOK 296875 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
