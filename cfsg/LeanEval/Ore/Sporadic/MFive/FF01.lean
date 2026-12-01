module

public import LeanEval.Ore.Sporadic.MFive.FFDef

public section

namespace CFSG.KC.MonPcFive

theorem ff_5 : ffOK 78125 15625 = true := by decide +kernel

theorem ff_6 : ffOK 93750 15625 = true := by decide +kernel

theorem ff_7 : ffOK 109375 15625 = true := by decide +kernel

theorem ff_8 : ffOK 125000 15625 = true := by decide +kernel

theorem ff_9 : ffOK 140625 15625 = true := by decide +kernel

end CFSG.KC.MonPcFive
