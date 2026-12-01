module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P5AR.Prog
public import LeanEval.Ore.Sporadic.B.P5AR.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.Check0
public import LeanEval.Ore.Sporadic.B.P5ANn.Check1
public import LeanEval.Ore.Sporadic.B.P5ANn.Check2
public import LeanEval.Ore.Sporadic.B.P5ANn.Check3
public import LeanEval.Ore.Sporadic.B.P5AR.Check0
public import LeanEval.Ore.Sporadic.B.P5AR.Check1
public import LeanEval.Ore.Sporadic.B.P5AR.Check2
public import LeanEval.Ore.Sporadic.B.P5AR.Check3

public section

namespace CFSG.LeanEval.Ore.P5AR

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [25, 76]
    [CFSG.KC.BM.P5AR.LL, CFSG.KC.BM.P5AR.WW] := by
  bm_reg_cert_mat [CFSG.KC.BM.P5AR, CFSG.KC.BM.P5ANn, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P5AR
