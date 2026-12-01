module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_25 : ffOK 390625 15625 = true := by decide +kernel

theorem ff_26 : ffOK 406250 15625 = true := by decide +kernel

theorem ff_27 : ffOK 421875 15625 = true := by decide +kernel

theorem ff_28 : ffOK 437500 15625 = true := by decide +kernel

theorem ff_29 : ffOK 453125 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
