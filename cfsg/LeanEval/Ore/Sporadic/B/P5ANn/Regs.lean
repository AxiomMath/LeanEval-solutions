module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Prog
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5ANn.Check4

public section

namespace CFSG.LeanEval.Ore.P5ANn

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [28, 11, 18, 20, 29, 30, 32, 34, 22]
    [CFSG.KC.BM.P5ANn.N, CFSG.KC.BM.P5ANn.T, CFSG.KC.BM.P5ANn.A, CFSG.KC.BM.P5ANn.B, CFSG.KC.BM.P5ANn.T2, CFSG.KC.BM.P5ANn.NT, CFSG.KC.BM.P5ANn.NA, CFSG.KC.BM.P5ANn.NB, CFSG.KC.BM.P5ANn.v65] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5ANn
