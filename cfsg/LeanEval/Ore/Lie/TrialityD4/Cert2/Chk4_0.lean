module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Check

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

public theorem chk_4_0 : chkGo 4 ((rowsP.drop 0).take 205) ((permL 4 |>.drop 0).take 205) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
