module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Prog
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check0
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check1
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check2
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check3
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check4
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check5
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check6
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check7
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check8
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check9
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check10
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check11
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check12
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check13
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check14
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check15
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check16
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check17
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check18
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check19
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check20
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check21
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check22
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check23
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check24
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check25
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check26
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check27
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check28
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Check29

public section

namespace CFSG.LeanEval.Ore.P5AW7_9

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1153, 3357]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW7_9.v45, CFSG.KC.BM.P5AW7_9.v46, CFSG.KC.BM.P5AW7_9.v68, CFSG.KC.BM.P5AW7_9.v470] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW7_9, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW7_9
