module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW6_7.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW6_7

open CFSG.KC.BM CFSG.KC.BM.P5AW6_7

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v77 * stripMat v131 = stripMat v131 * stripMat v77 * stripMat v43 := by
  rw [mul1 (C := v132) wf_v77 wf_v131 (by bm_strips4 CFSG.KC.BM.P5AW6_7.c_v132 69),
    ← mul1 (C := v132) wf_v133 wf_v43 (by bm_strips4 CFSG.KC.BM.P5AW6_7.c_fin 69), mul1 (C := v133) wf_v131 wf_v77 (by bm_strips4 CFSG.KC.BM.P5AW6_7.c_v133 69)]

end CFSG.LeanEval.Ore.P5AW6_7
