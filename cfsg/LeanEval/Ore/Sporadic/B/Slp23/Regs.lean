module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp23.Prog
public import LeanEval.Ore.Sporadic.B.Slp23.Wf
public import LeanEval.Ore.Sporadic.B.Slp23.Check0
public import LeanEval.Ore.Sporadic.B.Slp23.Check1
public import LeanEval.Ore.Sporadic.B.Slp23.Check2
public import LeanEval.Ore.Sporadic.B.Slp23.Check3
public import LeanEval.Ore.Sporadic.B.Slp23.Check4
public import LeanEval.Ore.Sporadic.B.Slp23.Check5
public import LeanEval.Ore.Sporadic.B.Slp23.Check6
public import LeanEval.Ore.Sporadic.B.Slp23.Check7
public import LeanEval.Ore.Sporadic.B.Slp23.Check8
public import LeanEval.Ore.Sporadic.B.Slp23.Check9
public import LeanEval.Ore.Sporadic.B.Slp23.Check10
public import LeanEval.Ore.Sporadic.B.Slp23.Check11
public import LeanEval.Ore.Sporadic.B.Slp23.Check12
public import LeanEval.Ore.Sporadic.B.Slp23.Check13
public import LeanEval.Ore.Sporadic.B.Slp23.Check14
public import LeanEval.Ore.Sporadic.B.Slp23.Check15
public import LeanEval.Ore.Sporadic.B.Slp23.Check16
public import LeanEval.Ore.Sporadic.B.Slp23.Check17
public import LeanEval.Ore.Sporadic.B.Slp23.Check18
public import LeanEval.Ore.Sporadic.B.Slp23.Check19
public import LeanEval.Ore.Sporadic.B.Slp23.Check20
public import LeanEval.Ore.Sporadic.B.Slp23.Check21
public import LeanEval.Ore.Sporadic.B.Slp23.Check22
public import LeanEval.Ore.Sporadic.B.Slp23.Check23
public import LeanEval.Ore.Sporadic.B.Slp23.Check24
public import LeanEval.Ore.Sporadic.B.Slp23.Check25
public import LeanEval.Ore.Sporadic.B.Slp23.Check26
public import LeanEval.Ore.Sporadic.B.Slp23.Check27
public import LeanEval.Ore.Sporadic.B.Slp23.Check28

public section

namespace CFSG.LeanEval.Ore.Slp23

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [149, 739, 247, 1000, 1003]
    [CFSG.KC.BM.S23.T, CFSG.KC.BM.S23.X, CFSG.KC.BM.S23.Z, CFSG.KC.BM.S23.A, CFSG.KC.BM.S23.B] := by
  bm_reg_cert_mat [CFSG.KC.BM.S23, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp23
