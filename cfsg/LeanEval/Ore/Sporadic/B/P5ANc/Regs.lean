module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5ANc.Prog
public import LeanEval.Ore.Sporadic.B.P5ANc.Wf
public import LeanEval.Ore.Sporadic.B.P5ANc.Check0
public import LeanEval.Ore.Sporadic.B.P5ANc.Check1
public import LeanEval.Ore.Sporadic.B.P5ANc.Check2
public import LeanEval.Ore.Sporadic.B.P5ANc.Check3

public section

namespace CFSG.LeanEval.Ore.P5ANc

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [24]
    [CFSG.KC.BM.P5ANc.W] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5ANc, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5ANc
