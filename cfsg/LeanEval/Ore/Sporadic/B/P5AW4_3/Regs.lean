module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Prog
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check0
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check1
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check2
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check3
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check4
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check5
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check6
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check7
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check8
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check9
public import LeanEval.Ore.Sporadic.B.P5AW4_3.Check10

public section

namespace CFSG.LeanEval.Ore.P5AW4_3

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1132, 2461]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW4_3.v29, CFSG.KC.BM.P5AW4_3.v30, CFSG.KC.BM.P5AW4_3.v46, CFSG.KC.BM.P5AW4_3.v172] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW4_3, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW4_3
