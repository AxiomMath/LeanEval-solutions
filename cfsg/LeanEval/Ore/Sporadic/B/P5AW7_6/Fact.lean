module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW7_6.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW7_6

open CFSG.KC.BM CFSG.KC.BM.P5AW7_6

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v67 * stripMat v126 = stripMat v126 * stripMat v67 * stripMat v45 := by
  rw [mul1 (C := v127) wf_v67 wf_v126 (by bm_strips4 CFSG.KC.BM.P5AW7_6.c_v127 69),
    ← mul1 (C := v127) wf_v128 wf_v45 (by bm_strips4 CFSG.KC.BM.P5AW7_6.c_fin 69), mul1 (C := v128) wf_v126 wf_v67 (by bm_strips4 CFSG.KC.BM.P5AW7_6.c_v128 69)]

end CFSG.LeanEval.Ore.P5AW7_6
