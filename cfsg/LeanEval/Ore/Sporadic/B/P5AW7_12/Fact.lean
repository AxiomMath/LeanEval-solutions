module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW7_12.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW7_12

open CFSG.KC.BM CFSG.KC.BM.P5AW7_12

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v68 * stripMat v112 = stripMat v112 * stripMat v68 * stripMat v46 := by
  rw [mul1 (C := v113) wf_v68 wf_v112 (by bm_strips4 CFSG.KC.BM.P5AW7_12.c_v113 69),
    ← mul1 (C := v113) wf_v114 wf_v46 (by bm_strips4 CFSG.KC.BM.P5AW7_12.c_fin 69), mul1 (C := v114) wf_v112 wf_v68 (by bm_strips4 CFSG.KC.BM.P5AW7_12.c_v114 69)]

end CFSG.LeanEval.Ore.P5AW7_12
