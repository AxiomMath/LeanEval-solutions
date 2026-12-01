module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Check

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

public theorem chk_7_0 : chkGo 7 ((rowsP.drop 0).take 205) ((permL 7 |>.drop 0).take 205) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
