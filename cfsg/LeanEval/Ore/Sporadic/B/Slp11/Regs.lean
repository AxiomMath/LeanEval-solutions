module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp11.Prog
public import LeanEval.Ore.Sporadic.B.Slp11.Wf
public import LeanEval.Ore.Sporadic.B.Slp11.Check0
public import LeanEval.Ore.Sporadic.B.Slp11.Check1
public import LeanEval.Ore.Sporadic.B.Slp11.Check2
public import LeanEval.Ore.Sporadic.B.Slp11.Check3
public import LeanEval.Ore.Sporadic.B.Slp11.Check4
public import LeanEval.Ore.Sporadic.B.Slp11.Check5
public import LeanEval.Ore.Sporadic.B.Slp11.Check6
public import LeanEval.Ore.Sporadic.B.Slp11.Check7
public import LeanEval.Ore.Sporadic.B.Slp11.Check8
public import LeanEval.Ore.Sporadic.B.Slp11.Check9
public import LeanEval.Ore.Sporadic.B.Slp11.Check10
public import LeanEval.Ore.Sporadic.B.Slp11.Check11
public import LeanEval.Ore.Sporadic.B.Slp11.Check12
public import LeanEval.Ore.Sporadic.B.Slp11.Check13
public import LeanEval.Ore.Sporadic.B.Slp11.Check14
public import LeanEval.Ore.Sporadic.B.Slp11.Check15

public section

namespace CFSG.LeanEval.Ore.Slp11

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [268, 402, 525, 540, 427, 776]
    [CFSG.KC.BM.S11.Y, CFSG.KC.BM.S11.X0, CFSG.KC.BM.S11.X1, CFSG.KC.BM.S11.X2, CFSG.KC.BM.S11.X3, CFSG.KC.BM.S11.N] := by
  bm_reg_cert_mat [CFSG.KC.BM.S11, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp11
