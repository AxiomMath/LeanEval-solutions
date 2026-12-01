module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp11A.Prog
public import LeanEval.Ore.Sporadic.B.Slp11A.Wf
public import LeanEval.Ore.Sporadic.B.Slp11A.Check0
public import LeanEval.Ore.Sporadic.B.Slp11A.Check1
public import LeanEval.Ore.Sporadic.B.Slp11A.Check2
public import LeanEval.Ore.Sporadic.B.Slp11A.Check3
public import LeanEval.Ore.Sporadic.B.Slp11A.Check4
public import LeanEval.Ore.Sporadic.B.Slp11A.Check5
public import LeanEval.Ore.Sporadic.B.Slp11A.Check6
public import LeanEval.Ore.Sporadic.B.Slp11A.Check7
public import LeanEval.Ore.Sporadic.B.Slp11A.Check8
public import LeanEval.Ore.Sporadic.B.Slp11A.Check9
public import LeanEval.Ore.Sporadic.B.Slp11A.Check10
public import LeanEval.Ore.Sporadic.B.Slp11A.Check11
public import LeanEval.Ore.Sporadic.B.Slp11A.Check12
public import LeanEval.Ore.Sporadic.B.Slp11A.Check13
public import LeanEval.Ore.Sporadic.B.Slp11A.Check14
public import LeanEval.Ore.Sporadic.B.Slp11A.Check15
public import LeanEval.Ore.Sporadic.B.Slp11A.Check16
public import LeanEval.Ore.Sporadic.B.Slp11A.Check17
public import LeanEval.Ore.Sporadic.B.Slp11A.Check18
public import LeanEval.Ore.Sporadic.B.Slp11A.Check19
public import LeanEval.Ore.Sporadic.B.Slp11A.Check20
public import LeanEval.Ore.Sporadic.B.Slp11A.Check21
public import LeanEval.Ore.Sporadic.B.Slp11A.Check22
public import LeanEval.Ore.Sporadic.B.Slp11A.Check23
public import LeanEval.Ore.Sporadic.B.Slp11A.Check24
public import LeanEval.Ore.Sporadic.B.Slp11A.Check25
public import LeanEval.Ore.Sporadic.B.Slp11A.Check26
public import LeanEval.Ore.Sporadic.B.Slp11A.Check27
public import LeanEval.Ore.Sporadic.B.Slp11A.Check28
public import LeanEval.Ore.Sporadic.B.Slp11A.Check29
public import LeanEval.Ore.Sporadic.B.Slp11A.Check30
public import LeanEval.Ore.Sporadic.B.Slp11A.Check31
public import LeanEval.Ore.Sporadic.B.Slp11A.Check32
public import LeanEval.Ore.Sporadic.B.Slp11A.Check33
public import LeanEval.Ore.Sporadic.B.Slp11A.Check34
public import LeanEval.Ore.Sporadic.B.Slp11A.Check35
public import LeanEval.Ore.Sporadic.B.Slp11A.Check36
public import LeanEval.Ore.Sporadic.B.Slp11A.Check37

public section

namespace CFSG.LeanEval.Ore.Slp11A

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [268, 402, 525, 540, 427, 776, 2072, 2073, 2225, 2226]
    [CFSG.KC.BM.S11A.Y, CFSG.KC.BM.S11A.X0, CFSG.KC.BM.S11A.X1, CFSG.KC.BM.S11A.X2, CFSG.KC.BM.S11A.X3, CFSG.KC.BM.S11A.N, CFSG.KC.BM.S11A.A2, CFSG.KC.BM.S11A.B2, CFSG.KC.BM.S11A.A1, CFSG.KC.BM.S11A.B1] := by
  bm_reg_cert_mat [CFSG.KC.BM.S11A, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp11A
