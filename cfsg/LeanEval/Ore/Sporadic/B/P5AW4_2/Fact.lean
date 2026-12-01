module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW4_2.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW4_2

open CFSG.KC.BM CFSG.KC.BM.P5AW4_2

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v63 * stripMat v116 = stripMat v116 * stripMat v63 * stripMat v28 := by
  rw [mul1 (C := v117) wf_v63 wf_v116 (by bm_strips4 CFSG.KC.BM.P5AW4_2.c_v117 69),
    ← mul1 (C := v117) wf_v118 wf_v28 (by bm_strips4 CFSG.KC.BM.P5AW4_2.c_fin 69), mul1 (C := v118) wf_v116 wf_v63 (by bm_strips4 CFSG.KC.BM.P5AW4_2.c_v118 69)]

end CFSG.LeanEval.Ore.P5AW4_2
