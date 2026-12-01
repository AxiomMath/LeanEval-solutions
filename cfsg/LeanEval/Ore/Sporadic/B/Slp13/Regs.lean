module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp13.Prog
public import LeanEval.Ore.Sporadic.B.Slp13.Wf
public import LeanEval.Ore.Sporadic.B.Slp13.Check0
public import LeanEval.Ore.Sporadic.B.Slp13.Check1
public import LeanEval.Ore.Sporadic.B.Slp13.Check2
public import LeanEval.Ore.Sporadic.B.Slp13.Check3
public import LeanEval.Ore.Sporadic.B.Slp13.Check4
public import LeanEval.Ore.Sporadic.B.Slp13.Check5
public import LeanEval.Ore.Sporadic.B.Slp13.Check6
public import LeanEval.Ore.Sporadic.B.Slp13.Check7
public import LeanEval.Ore.Sporadic.B.Slp13.Check8
public import LeanEval.Ore.Sporadic.B.Slp13.Check9
public import LeanEval.Ore.Sporadic.B.Slp13.Check10
public import LeanEval.Ore.Sporadic.B.Slp13.Check11
public import LeanEval.Ore.Sporadic.B.Slp13.Check12
public import LeanEval.Ore.Sporadic.B.Slp13.Check13
public import LeanEval.Ore.Sporadic.B.Slp13.Check14
public import LeanEval.Ore.Sporadic.B.Slp13.Check15
public import LeanEval.Ore.Sporadic.B.Slp13.Check16
public import LeanEval.Ore.Sporadic.B.Slp13.Check17
public import LeanEval.Ore.Sporadic.B.Slp13.Check18
public import LeanEval.Ore.Sporadic.B.Slp13.Check19

public section

namespace CFSG.LeanEval.Ore.Slp13

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [160, 219, 68, 82, 98, 139, 388, 397, 472, 515, 487]
    [CFSG.KC.BM.S13.T, CFSG.KC.BM.S13.X, CFSG.KC.BM.S13.S1, CFSG.KC.BM.S13.S2, CFSG.KC.BM.S13.S3, CFSG.KC.BM.S13.A_b, CFSG.KC.BM.S13.W_b, CFSG.KC.BM.S13.A_a, CFSG.KC.BM.S13.W_a, CFSG.KC.BM.S13.C52, CFSG.KC.BM.S13.V52] := by
  bm_reg_cert_mat [CFSG.KC.BM.S13, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp13
