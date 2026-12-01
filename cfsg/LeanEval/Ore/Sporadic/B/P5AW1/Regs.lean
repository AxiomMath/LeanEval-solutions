module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW1.Prog
public import LeanEval.Ore.Sporadic.B.P5AW1.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW1.Check0
public import LeanEval.Ore.Sporadic.B.P5AW1.Check1
public import LeanEval.Ore.Sporadic.B.P5AW1.Check2
public import LeanEval.Ore.Sporadic.B.P5AW1.Check3
public import LeanEval.Ore.Sporadic.B.P5AW1.Check4
public import LeanEval.Ore.Sporadic.B.P5AW1.Check5
public import LeanEval.Ore.Sporadic.B.P5AW1.Check6
public import LeanEval.Ore.Sporadic.B.P5AW1.Check7
public import LeanEval.Ore.Sporadic.B.P5AW1.Check8
public import LeanEval.Ore.Sporadic.B.P5AW1.Check9
public import LeanEval.Ore.Sporadic.B.P5AW1.Check10

public section

namespace CFSG.LeanEval.Ore.P5AW1

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1216, 2270]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW1.v50, CFSG.KC.BM.P5AW1.v51, CFSG.KC.BM.P5AW1.v122, CFSG.KC.BM.P5AW1.v172] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW1, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW1
