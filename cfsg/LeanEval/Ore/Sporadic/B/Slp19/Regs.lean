module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp19.Prog
public import LeanEval.Ore.Sporadic.B.Slp19.Wf
public import LeanEval.Ore.Sporadic.B.Slp19.Check0
public import LeanEval.Ore.Sporadic.B.Slp19.Check1
public import LeanEval.Ore.Sporadic.B.Slp19.Check2
public import LeanEval.Ore.Sporadic.B.Slp19.Check3
public import LeanEval.Ore.Sporadic.B.Slp19.Check4
public import LeanEval.Ore.Sporadic.B.Slp19.Check5
public import LeanEval.Ore.Sporadic.B.Slp19.Check6
public import LeanEval.Ore.Sporadic.B.Slp19.Check7
public import LeanEval.Ore.Sporadic.B.Slp19.Check8

public section

namespace CFSG.LeanEval.Ore.Slp19

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [57, 96, 362, 363, 369]
    [CFSG.KC.BM.S19.T, CFSG.KC.BM.S19.X, CFSG.KC.BM.S19.A, CFSG.KC.BM.S19.B, CFSG.KC.BM.S19.W] := by
  bm_reg_cert_mat [CFSG.KC.BM.S19, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp19
