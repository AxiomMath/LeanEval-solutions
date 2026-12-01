module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp17.Prog
public import LeanEval.Ore.Sporadic.B.Slp17.Wf
public import LeanEval.Ore.Sporadic.B.Slp17.Check0
public import LeanEval.Ore.Sporadic.B.Slp17.Check1
public import LeanEval.Ore.Sporadic.B.Slp17.Check2
public import LeanEval.Ore.Sporadic.B.Slp17.Check3
public import LeanEval.Ore.Sporadic.B.Slp17.Check4
public import LeanEval.Ore.Sporadic.B.Slp17.Check5
public import LeanEval.Ore.Sporadic.B.Slp17.Check6
public import LeanEval.Ore.Sporadic.B.Slp17.Check7
public import LeanEval.Ore.Sporadic.B.Slp17.Check8
public import LeanEval.Ore.Sporadic.B.Slp17.Check9
public import LeanEval.Ore.Sporadic.B.Slp17.Check10
public import LeanEval.Ore.Sporadic.B.Slp17.Check11
public import LeanEval.Ore.Sporadic.B.Slp17.Check12
public import LeanEval.Ore.Sporadic.B.Slp17.Check13
public import LeanEval.Ore.Sporadic.B.Slp17.Check14
public import LeanEval.Ore.Sporadic.B.Slp17.Check15

public section

namespace CFSG.LeanEval.Ore.Slp17

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [48, 221, 76, 89, 61, 240, 258, 27, 297, 324]
    [CFSG.KC.BM.S17.T, CFSG.KC.BM.S17.X, CFSG.KC.BM.S17.K1, CFSG.KC.BM.S17.K2, CFSG.KC.BM.S17.K0, CFSG.KC.BM.S17.A_a, CFSG.KC.BM.S17.W_a, CFSG.KC.BM.S17.A_b, CFSG.KC.BM.S17.W_b, CFSG.KC.BM.S17.W_c] := by
  bm_reg_cert_mat [CFSG.KC.BM.S17, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp17
