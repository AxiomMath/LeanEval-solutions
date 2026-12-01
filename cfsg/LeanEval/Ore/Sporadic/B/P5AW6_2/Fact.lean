module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW6_2.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW6_2

open CFSG.KC.BM CFSG.KC.BM.P5AW6_2

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v72 * stripMat v126 = stripMat v126 * stripMat v72 * stripMat v38 := by
  rw [mul1 (C := v127) wf_v72 wf_v126 (by bm_strips4 CFSG.KC.BM.P5AW6_2.c_v127 69),
    ← mul1 (C := v127) wf_v128 wf_v38 (by bm_strips4 CFSG.KC.BM.P5AW6_2.c_fin 69), mul1 (C := v128) wf_v126 wf_v72 (by bm_strips4 CFSG.KC.BM.P5AW6_2.c_v128 69)]

end CFSG.LeanEval.Ore.P5AW6_2
