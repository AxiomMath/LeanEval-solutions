module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW5_6

open CFSG.KC.BM CFSG.KC.BM.P5AW5_6

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v61 * stripMat v115 = stripMat v115 * stripMat v61 * stripMat v35 := by
  rw [mul1 (C := v116) wf_v61 wf_v115 (by bm_strips4 CFSG.KC.BM.P5AW5_6.c_v116 69),
    ← mul1 (C := v116) wf_v117 wf_v35 (by bm_strips4 CFSG.KC.BM.P5AW5_6.c_fin 69), mul1 (C := v117) wf_v115 wf_v61 (by bm_strips4 CFSG.KC.BM.P5AW5_6.c_v117 69)]

end CFSG.LeanEval.Ore.P5AW5_6
