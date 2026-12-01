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

/-- instructions `968..991` of `prog` (they read only registers `110`, `161`) -/
@[expose] def progQ : List Ins :=
  [.pwr 17 161 1088, .mu 1088 1088 1089, .mu 1089 110 1090, .mu 1090 1088 1091, .mu 1091 1088 1092, .mu 1092 1088 1093, .mu 1093 1088 1094, .mu 1094 110 1095, .mu 1095 1088 1096, .pwr 4 1096 1097, .mu 161 161 1098, .mu 1098 161 1099, .mu 1099 161 1100, .mu 1100 110 1101, .mu 1101 161 1102, .mu 1102 161 1103, .mu 1103 110 1104, .mu 1104 161 1105, .mu 1105 161 1106, .mu 1106 110 1107, .mu 1107 161 1108, .pwr 3 1108 1109, .mu 1097 1109 1110, .pwr 8 1110 1111]

/-- instructions `998..1014` of `prog` (they read only registers `1`, `2`, `1111`, `1125`) -/
@[expose] def progC : List Ins :=
  [.pwr 2 2 1127, .mu 2 1 1128, .mu 1128 2 1129, .mu 1129 2 1130, .mu 1130 1127 1131, .mu 1131 2 1132, .mu 1132 1111 1133, .mu 1133 1127 1134, .mu 1134 2 1135, .mu 1135 1127 1136, .mu 1136 1127 1137, .mu 1137 1 1138, .mu 1138 1127 1139, .mu 1111 1139 1140, .mu 1139 1125 1141, .pwr 2 1141 1142, .mu 1142 1140 1143]

theorem regsQ_ok : RegsOK progQ [(110, some CFSG.KC.BM.P3A.v142), (161, some CFSG.KC.BM.P3A.v168)] false
    [1110, 1111] [CFSG.KC.BM.P3A.Q_16b, CFSG.KC.BM.P3A.Y_16b] := by
  bm_reg_cert_mat [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

theorem regsC_ok : RegsOK progC [(1, some Seeds.A1), (2, some Seeds.A2),
    (1111, some CFSG.KC.BM.P3A.Y_16b), (1125, some CFSG.KC.BM.P3A.ZB)] false
    [1143] [CFSG.KC.BM.P3A.C_16b] := by
  bm_reg_cert_mat [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P3A
