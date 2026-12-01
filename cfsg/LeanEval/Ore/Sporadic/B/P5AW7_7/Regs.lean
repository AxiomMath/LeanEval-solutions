module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Prog
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check0
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check1
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check2
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check3
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check4
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check5
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check6
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check7
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check8
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check9
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Check10

public section

namespace CFSG.LeanEval.Ore.P5AW7_7

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1221, 2330]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW7_7.v44, CFSG.KC.BM.P5AW7_7.v45, CFSG.KC.BM.P5AW7_7.v86, CFSG.KC.BM.P5AW7_7.v161] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW7_7, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW7_7
