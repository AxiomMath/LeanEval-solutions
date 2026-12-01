module

public import LeanEval.Ore.Sporadic.M3B.P16S.Infra
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Data

public section

namespace CFSG.LeanEval.Ore.M3B.H5

theorem chkS1 : chk WS1 MS1 = true := by decide +kernel

theorem chkS2 : chk WS2 MS2 = true := by decide +kernel

theorem chkC3 : chk WC3 MC3 = true := by decide +kernel

theorem chkT0 : chk WT0 MT0 = true := by decide +kernel

theorem chkT1 : chk WT1 MT1 = true := by decide +kernel

theorem chkT2 : chk WT2 MT2 = true := by decide +kernel

end CFSG.LeanEval.Ore.M3B.H5

end
