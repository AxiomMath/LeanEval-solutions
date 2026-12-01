module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.SlpB3.Prog
public import LeanEval.Ore.Sporadic.B.SlpB3.Wf
public import LeanEval.Ore.Sporadic.B.SlpB3.Check0
public import LeanEval.Ore.Sporadic.B.SlpB3.Check1
public import LeanEval.Ore.Sporadic.B.SlpB3.Check2
public import LeanEval.Ore.Sporadic.B.SlpB3.Check3
public import LeanEval.Ore.Sporadic.B.SlpB3.Check4
public import LeanEval.Ore.Sporadic.B.SlpB3.Check5
public import LeanEval.Ore.Sporadic.B.SlpB3.Check6
public import LeanEval.Ore.Sporadic.B.SlpB3.Check7
public import LeanEval.Ore.Sporadic.B.SlpB3.Check8
public import LeanEval.Ore.Sporadic.B.SlpB3.Check9
public import LeanEval.Ore.Sporadic.B.SlpB3.Check10
public import LeanEval.Ore.Sporadic.B.SlpB3.Check11
public import LeanEval.Ore.Sporadic.B.SlpB3.Check12
public import LeanEval.Ore.Sporadic.B.SlpB3.Check13
public import LeanEval.Ore.Sporadic.B.SlpB3.Check14
public import LeanEval.Ore.Sporadic.B.SlpB3.Check15
public import LeanEval.Ore.Sporadic.B.SlpB3.Check16
public import LeanEval.Ore.Sporadic.B.SlpB3.Check17
public import LeanEval.Ore.Sporadic.B.SlpB3.Check18
public import LeanEval.Ore.Sporadic.B.SlpB3.Check19

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [225, 360, 365, 367, 369, 372, 375, 379, 382, 340, 357]
    [CFSG.KC.BM.SB3.T, CFSG.KC.BM.SB3.X0, CFSG.KC.BM.SB3.X1, CFSG.KC.BM.SB3.X2, CFSG.KC.BM.SB3.X3, CFSG.KC.BM.SB3.X4, CFSG.KC.BM.SB3.X5, CFSG.KC.BM.SB3.X6, CFSG.KC.BM.SB3.X7, CFSG.KC.BM.SB3.M0, CFSG.KC.BM.SB3.M1] := by
  bm_reg_cert_mat [CFSG.KC.BM.SB3, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.SlpB3
