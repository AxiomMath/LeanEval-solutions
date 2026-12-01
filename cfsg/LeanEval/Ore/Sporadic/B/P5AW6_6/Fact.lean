module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW6_6.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW6_6

open CFSG.KC.BM CFSG.KC.BM.P5AW6_6

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v75 * stripMat v120 = stripMat v120 * stripMat v75 * stripMat v41 := by
  rw [mul1 (C := v121) wf_v75 wf_v120 (by bm_strips4 CFSG.KC.BM.P5AW6_6.c_v121 69),
    ← mul1 (C := v121) wf_v122 wf_v41 (by bm_strips4 CFSG.KC.BM.P5AW6_6.c_fin 69), mul1 (C := v122) wf_v120 wf_v75 (by bm_strips4 CFSG.KC.BM.P5AW6_6.c_v122 69)]

end CFSG.LeanEval.Ore.P5AW6_6
