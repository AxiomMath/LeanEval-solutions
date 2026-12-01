module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Check

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

public theorem chk_7_3 : chkGo 7 ((rowsP.drop 615).take 205) ((permL 7 |>.drop 615).take 205) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
