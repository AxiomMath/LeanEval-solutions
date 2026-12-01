module

public import LeanEval.Ore.Sporadic.OmO10.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp
public import LeanEval.Ore.Sporadic.CertKitOm.Roots
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_0
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_1
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_2
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_3
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_4
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_5
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_6
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_7
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_8
public import LeanEval.Ore.Sporadic.OmO10.CheckS88_89_9

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.CertKitOm.OmO10

theorem pair_88_89 : data.pairOK 88 89 = true := by
  refine CertData.pairOK_of_roots data 88 89 50 10 (by norm_num) (by decide) (by decide +kernel) ?_
  intro r hr
  interval_cases r
  · exact root_88_89_0
  · exact root_88_89_1
  · exact root_88_89_2
  · exact root_88_89_3
  · exact root_88_89_4
  · exact root_88_89_5
  · exact root_88_89_6
  · exact root_88_89_7
  · exact root_88_89_8
  · exact root_88_89_9

end CFSG.LeanEval.Ore.CertKitOm.OmO10
