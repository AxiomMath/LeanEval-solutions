module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW5_1.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW5_1

open CFSG.KC.BM CFSG.KC.BM.P5AW5_1

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v54 * stripMat v106 = stripMat v106 * stripMat v54 * stripMat v31 := by
  rw [mul1 (C := v107) wf_v54 wf_v106 (by bm_strips4 CFSG.KC.BM.P5AW5_1.c_v107 69),
    ← mul1 (C := v107) wf_v108 wf_v31 (by bm_strips4 CFSG.KC.BM.P5AW5_1.c_fin 69), mul1 (C := v108) wf_v106 wf_v54 (by bm_strips4 CFSG.KC.BM.P5AW5_1.c_v108 69)]

end CFSG.LeanEval.Ore.P5AW5_1
