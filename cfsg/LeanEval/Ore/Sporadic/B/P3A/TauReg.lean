module

public import Certificates.Kernel.BabyMonster.RegTabMat
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Wf
public import LeanEval.Ore.Sporadic.B.P3A.Prog
public import LeanEval.Ore.Sporadic.B.P3A.Check0
public import LeanEval.Ore.Sporadic.B.P3A.Check1
public import LeanEval.Ore.Sporadic.B.P3A.Check2

/-!
# Register `34` from the first 32 instructions of `prog`

`reg 34 = v50` is the `2A` involution `τ` inverting `reg 37` and centralising `reg 110`, `reg 161`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.Reg CFSG.Monster.B.Primes.Native

/-- the first 32 instructions of `prog` -/
@[expose] def progTau : List Ins := [.mu 1 2 3, .mu 3 2 4, .mu 3 4 5, .mu 3 5 6, .mu 6 3 7, .mu 7 4 8, .mu 3 8 9, .mu 9 4 10, .mu 7 10 11, .mu 11 9 12, .pwr 2 2 13, .mu 6 7 14, .pwr 17 14 15, .mu 13 15 16, .mu 16 2 17, .pwr 22 12 18, .mu 17 18 19, .pwr 3 19 20, .pwr 54 3 21, .mu 21 15 22, .mu 22 3 23, .mu 23 18 24, .mu 24 18 25, .mu 24 25 26, .mu 24 26 27, .mu 27 24 28, .mu 28 25 29, .mu 28 29 30, .mu 18 30 31, .pwr 3 31 32, .mu 32 30 33, .mu 33 31 34]

theorem regsTau_ok : RegsOK progTau [(1, some Seeds.A1), (2, some Seeds.A2)] true [34]
    [CFSG.KC.BM.P3A.v50] := by
  bm_reg_cert_mat [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

end CFSG.LeanEval.Ore.P3A
