module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW3_2.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW3_2

open CFSG.KC.BM CFSG.KC.BM.P5AW3_2

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v88 * stripMat v168 = stripMat v168 * stripMat v88 * stripMat v21 := by
  rw [mul1 (C := v169) wf_v88 wf_v168 (by bm_strips4 CFSG.KC.BM.P5AW3_2.c_v169 69),
    ← mul1 (C := v169) wf_v170 wf_v21 (by bm_strips4 CFSG.KC.BM.P5AW3_2.c_fin 69), mul1 (C := v170) wf_v168 wf_v88 (by bm_strips4 CFSG.KC.BM.P5AW3_2.c_v170 69)]

end CFSG.LeanEval.Ore.P5AW3_2
