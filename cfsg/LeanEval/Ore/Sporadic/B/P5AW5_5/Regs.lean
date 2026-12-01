module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Prog
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check0
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check1
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check2
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check3
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check4
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check5
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check6
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Check7

public section

namespace CFSG.LeanEval.Ore.P5AW5_5

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1298, 2307]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW5_5.v35, CFSG.KC.BM.P5AW5_5.v36, CFSG.KC.BM.P5AW5_5.v59, CFSG.KC.BM.P5AW5_5.v112] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW5_5, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW5_5
