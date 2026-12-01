module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Check

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

public theorem chk_3_1 : chkGo 3 ((rowsP.drop 205).take 205) ((permL 3 |>.drop 205).take 205) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
