module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Prog
public import LeanEval.Ore.Sporadic.B.P3A.Wf
public import LeanEval.Ore.Sporadic.B.P3A.Check0
public import LeanEval.Ore.Sporadic.B.P3A.Check1
public import LeanEval.Ore.Sporadic.B.P3A.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Check3
public import LeanEval.Ore.Sporadic.B.P3A.Check4
public import LeanEval.Ore.Sporadic.B.P3A.Check5
public import LeanEval.Ore.Sporadic.B.P3A.Check6
public import LeanEval.Ore.Sporadic.B.P3A.Check7
public import LeanEval.Ore.Sporadic.B.P3A.Check8
public import LeanEval.Ore.Sporadic.B.P3A.Check9
public import LeanEval.Ore.Sporadic.B.P3A.Check10
public import LeanEval.Ore.Sporadic.B.P3A.Check11
public import LeanEval.Ore.Sporadic.B.P3A.Check12
public import LeanEval.Ore.Sporadic.B.P3A.Check13
public import LeanEval.Ore.Sporadic.B.P3A.Check14
public import LeanEval.Ore.Sporadic.B.P3A.Check15
public import LeanEval.Ore.Sporadic.B.P3A.Check16
public import LeanEval.Ore.Sporadic.B.P3A.Check17
public import LeanEval.Ore.Sporadic.B.P3A.Check18
public import LeanEval.Ore.Sporadic.B.P3A.Check19
public import LeanEval.Ore.Sporadic.B.P3A.Check20
public import LeanEval.Ore.Sporadic.B.P3A.Check21
public import LeanEval.Ore.Sporadic.B.P3A.Check22
public import LeanEval.Ore.Sporadic.B.P3A.Check23
public import LeanEval.Ore.Sporadic.B.P3A.Check24
public import LeanEval.Ore.Sporadic.B.P3A.Check25
public import LeanEval.Ore.Sporadic.B.P3A.Check26
public import LeanEval.Ore.Sporadic.B.P3A.Check27
public import LeanEval.Ore.Sporadic.B.P3A.Check28
public import LeanEval.Ore.Sporadic.B.P3A.Check29
public import LeanEval.Ore.Sporadic.B.P3A.Check30
public import LeanEval.Ore.Sporadic.B.P3A.Check31
public import LeanEval.Ore.Sporadic.B.P3A.Check32
public import LeanEval.Ore.Sporadic.B.P3A.Check33
public import LeanEval.Ore.Sporadic.B.P3A.Check34
public import LeanEval.Ore.Sporadic.B.P3A.Check35
public import LeanEval.Ore.Sporadic.B.P3A.Check36
public import LeanEval.Ore.Sporadic.B.P3A.Check37
public import LeanEval.Ore.Sporadic.B.P3A.Check38
public import LeanEval.Ore.Sporadic.B.P3A.Check39
public import LeanEval.Ore.Sporadic.B.P3A.Check40
public import LeanEval.Ore.Sporadic.B.P3A.Check41
public import LeanEval.Ore.Sporadic.B.P3A.Check42
public import LeanEval.Ore.Sporadic.B.P3A.Check43
public import LeanEval.Ore.Sporadic.B.P3A.Check44
public import LeanEval.Ore.Sporadic.B.P3A.Check45
public import LeanEval.Ore.Sporadic.B.P3A.Check46
public import LeanEval.Ore.Sporadic.B.P3A.Check47
public import LeanEval.Ore.Sporadic.B.P3A.Check48
public import LeanEval.Ore.Sporadic.B.P3A.Check49
public import LeanEval.Ore.Sporadic.B.P3A.Check50
public import LeanEval.Ore.Sporadic.B.P3A.Check51
public import LeanEval.Ore.Sporadic.B.P3A.Check52
public import LeanEval.Ore.Sporadic.B.P3A.Check53

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.Reg CFSG.Monster.B.Primes.Native

/-- the last six instructions `992..997` of `prog` (they only read registers `1`, `2`) -/
@[expose] def progZB : List Ins :=
  [.mu 1 2 1113, .mu 1113 2 1114, .mu 1113 1113 1115, .mu 1115 1115 1116, .mu 1116 1114 1117,
    .pwr 24 1117 1125]

theorem regsZB_ok : RegsOK progZB [(1, some Seeds.A1), (2, some Seeds.A2)] true [1125]
    [CFSG.KC.BM.P3A.ZB] := by
  bm_reg_cert_mat [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P3A
