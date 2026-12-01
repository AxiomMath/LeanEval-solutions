module

public import LeanEval.Ore.Sporadic.OmO10.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp
public import LeanEval.Ore.Sporadic.CertKitOm.Roots
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_0
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_1
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_2
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_3
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_4
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_5
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_6
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_7
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_8
public import LeanEval.Ore.Sporadic.OmO10.CheckS82_83_9

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.CertKitOm.OmO10

theorem pair_82_83 : data.pairOK 82 83 = true := by
  refine CertData.pairOK_of_roots data 82 83 50 10 (by norm_num) (by decide) (by decide +kernel) ?_
  intro r hr
  interval_cases r
  · exact root_82_83_0
  · exact root_82_83_1
  · exact root_82_83_2
  · exact root_82_83_3
  · exact root_82_83_4
  · exact root_82_83_5
  · exact root_82_83_6
  · exact root_82_83_7
  · exact root_82_83_8
  · exact root_82_83_9

end CFSG.LeanEval.Ore.CertKitOm.OmO10
