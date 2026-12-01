module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.Slp31.Prog
public import LeanEval.Ore.Sporadic.B.Slp31.Wf
public import LeanEval.Ore.Sporadic.B.Slp31.Check0
public import LeanEval.Ore.Sporadic.B.Slp31.Check1
public import LeanEval.Ore.Sporadic.B.Slp31.Check2
public import LeanEval.Ore.Sporadic.B.Slp31.Check3
public import LeanEval.Ore.Sporadic.B.Slp31.Check4
public import LeanEval.Ore.Sporadic.B.Slp31.Check5

public section

namespace CFSG.LeanEval.Ore.Slp31

open CFSG.KC.BM CFSG.KC.BM.Reg

theorem regs_ok : RegsOK prog [(1, some Seeds.A1), (2, some Seeds.A2)] true [52, 201]
    [CFSG.KC.BM.S31.T, CFSG.KC.BM.S31.X] := by
  bm_reg_cert_mat [CFSG.KC.BM.S31, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.Slp31
