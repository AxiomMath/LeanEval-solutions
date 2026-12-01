module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Prog
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check0
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check1
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check2
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check3
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check4
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check5
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check6
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Check7

public section

namespace CFSG.LeanEval.Ore.P5AW5_6

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [11, 700, 701, 1254, 2268]
    [CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5AW5_6.v34, CFSG.KC.BM.P5AW5_6.v35, CFSG.KC.BM.P5AW5_6.v61, CFSG.KC.BM.P5AW5_6.v115] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AW5_6, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AW5_6
