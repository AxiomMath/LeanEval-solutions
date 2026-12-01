module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Wf
public import LeanEval.Ore.Sporadic.B.P3A.Prog
public import LeanEval.Ore.Sporadic.B.P3A.Check0
public import LeanEval.Ore.Sporadic.B.P3A.Check1
public import LeanEval.Ore.Sporadic.B.P3A.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Check3
public import LeanEval.Ore.Sporadic.B.P3A.Check4
public import LeanEval.Ore.Sporadic.B.P3A.Check5
public import LeanEval.Ore.Sporadic.B.P3A.Check6
public import LeanEval.Ore.Sporadic.B.P3A.Check7
public import LeanEval.Ore.Sporadic.B.P3A.Check8

/-!
# Register facts for `reg 37`, `reg 110`, `reg 161` from the program prefix

The first 157 instructions of `prog` already produce registers `37`, `110`, `161`
(each written exactly once), so their `bMat`s are checked from `Check0` – `Check8` only.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.Reg CFSG.Monster.B.Primes.Native

/-- the first 157 instructions of `prog` -/
@[expose] def progPre : List Ins := [.mu 1 2 3, .mu 3 2 4, .mu 3 4 5, .mu 3 5 6, .mu 6 3 7, .mu 7 4 8, .mu 3 8 9, .mu 9 4 10, .mu 7 10 11, .mu 11 9 12, .pwr 2 2 13, .mu 6 7 14, .pwr 17 14 15, .mu 13 15 16, .mu 16 2 17, .pwr 22 12 18, .mu 17 18 19, .pwr 3 19 20, .pwr 54 3 21, .mu 21 15 22, .mu 22 3 23, .mu 23 18 24, .mu 24 18 25, .mu 24 25 26, .mu 24 26 27, .mu 27 24 28, .mu 28 25 29, .mu 28 29 30, .mu 18 30 31, .pwr 3 31 32, .mu 32 30 33, .mu 33 31 34, .mu 12 20 35, .mu 12 34 36, .pwr 14 35 37, .mu 37 35 38, .pwr 12 36 39, .pwr 13 38 40, .pwr 10 39 41, .mu 40 39 42, .mu 42 38 43, .mu 43 39 44, .mu 44 41 45, .mu 45 41 46, .mu 46 39 47, .mu 47 40 48, .mu 48 39 49, .mu 49 39 50, .mu 50 39 51, .mu 51 40 52, .mu 52 39 53, .mu 53 39 54, .mu 54 40 55, .mu 55 39 56, .mu 56 41 57, .mu 57 40 58, .mu 58 41 59, .mu 59 41 60, .mu 60 39 61, .pwr 11 61 62, .mu 41 41 63, .mu 63 40 64, .mu 64 40 65, .mu 65 40 66, .mu 66 41 67, .mu 67 39 68, .mu 68 39 69, .mu 69 38 70, .mu 70 39 71, .mu 71 38 72, .mu 72 40 73, .mu 73 38 74, .mu 74 40 75, .mu 75 39 76, .mu 76 40 77, .mu 77 39 78, .mu 78 38 79, .mu 79 40 80, .mu 80 40 81, .mu 81 40 82, .mu 82 40 83, .mu 83 38 84, .mu 39 41 87, .mu 87 38 88, .mu 88 41 89, .mu 89 41 90, .mu 90 39 91, .mu 91 41 92, .mu 92 40 93, .mu 93 38 94, .mu 94 41 95, .mu 95 39 96, .mu 96 40 97, .mu 97 62 98, .mu 38 41 99, .mu 99 39 100, .mu 100 40 101, .mu 101 38 102, .mu 102 39 103, .mu 103 41 104, .mu 104 39 105, .mu 105 39 106, .mu 106 40 107, .mu 107 39 108, .mu 108 41 109, .mu 98 109 110, .mu 39 41 111, .mu 111 38 112, .mu 112 41 113, .mu 113 41 114, .mu 114 39 115, .mu 115 41 116, .mu 116 40 117, .mu 117 38 118, .mu 118 41 119, .mu 119 39 120, .mu 120 40 121, .mu 121 62 122, .mu 38 41 123, .mu 123 39 124, .mu 124 40 125, .mu 125 38 126, .mu 126 39 127, .mu 127 41 128, .mu 128 39 129, .mu 129 39 130, .mu 130 40 131, .mu 131 39 132, .mu 132 41 133, .mu 122 133 134, .mu 38 39 135, .mu 135 38 136, .mu 136 40 137, .mu 137 39 138, .mu 138 40 139, .mu 139 41 140, .mu 140 41 141, .mu 141 38 142, .mu 142 41 143, .mu 143 38 144, .mu 144 41 145, .mu 145 39 146, .mu 146 84 147, .mu 41 39 148, .mu 148 40 149, .mu 149 39 150, .mu 150 40 151, .mu 151 39 152, .mu 152 39 153, .mu 153 38 154, .mu 154 41 155, .mu 155 38 156, .mu 156 40 157, .mu 157 41 158, .mu 158 40 159, .mu 147 159 160, .mu 134 160 161]

theorem regsPre_ok : RegsOK progPre [(1, some Seeds.A1), (2, some Seeds.A2)] true [37, 110, 161]
    [CFSG.KC.BM.P3A.S0, CFSG.KC.BM.P3A.v142, CFSG.KC.BM.P3A.v168] := by
  bm_reg_cert_mat [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P3A
