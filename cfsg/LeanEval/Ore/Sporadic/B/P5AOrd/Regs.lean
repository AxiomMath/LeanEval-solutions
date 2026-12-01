module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AOrd.Prog
public import LeanEval.Ore.Sporadic.B.P5AOrd.Wf
public import LeanEval.Ore.Sporadic.B.P5AOrd.Check0
public import LeanEval.Ore.Sporadic.B.P5AOrd.Check1
public import LeanEval.Ore.Sporadic.B.P5AOrd.Check2

public section

namespace CFSG.LeanEval.Ore.P5AOrd

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [2, 11, 12, 13, 14]
    [CFSG.KC.BM.P5AOrd.G2, CFSG.KC.BM.P5AOrd.P5, CFSG.KC.BM.P5AOrd.P10, CFSG.KC.BM.P5AOrd.P35, CFSG.KC.BM.P5AOrd.P70] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AOrd, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AOrd
