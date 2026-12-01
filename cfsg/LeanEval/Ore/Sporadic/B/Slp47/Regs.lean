module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp47.Prog
public import LeanEval.Ore.Sporadic.B.Slp47.Wf
public import LeanEval.Ore.Sporadic.B.Slp47.Check0
public import LeanEval.Ore.Sporadic.B.Slp47.Check1
public import LeanEval.Ore.Sporadic.B.Slp47.Check2
public import LeanEval.Ore.Sporadic.B.Slp47.Check3
public import LeanEval.Ore.Sporadic.B.Slp47.Check4
public import LeanEval.Ore.Sporadic.B.Slp47.Check5

public section

namespace CFSG.LeanEval.Ore.Slp47

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [1, 3]
    [CFSG.KC.BM.S47.T47, CFSG.KC.BM.S47.X47] := by
  bm_reg_cert_mat [CFSG.KC.BM.S47, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp47
