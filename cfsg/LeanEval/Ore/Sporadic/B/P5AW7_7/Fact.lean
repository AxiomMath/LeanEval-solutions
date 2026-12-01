module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW7_7

open CFSG.KC.BM CFSG.KC.BM.P5AW7_7

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v86 * stripMat v161 = stripMat v161 * stripMat v86 * stripMat v45 := by
  rw [mul1 (C := v162) wf_v86 wf_v161 (by bm_strips4 CFSG.KC.BM.P5AW7_7.c_v162 69),
    ← mul1 (C := v162) wf_v163 wf_v45 (by bm_strips4 CFSG.KC.BM.P5AW7_7.c_fin 69), mul1 (C := v163) wf_v161 wf_v86 (by bm_strips4 CFSG.KC.BM.P5AW7_7.c_v163 69)]

end CFSG.LeanEval.Ore.P5AW7_7
