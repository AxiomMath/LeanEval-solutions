module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW5_4.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW5_4

open CFSG.KC.BM CFSG.KC.BM.P5AW5_4

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v59 * stripMat v113 = stripMat v113 * stripMat v59 * stripMat v33 := by
  rw [mul1 (C := v114) wf_v59 wf_v113 (by bm_strips4 CFSG.KC.BM.P5AW5_4.c_v114 69),
    ← mul1 (C := v114) wf_v115 wf_v33 (by bm_strips4 CFSG.KC.BM.P5AW5_4.c_fin 69), mul1 (C := v115) wf_v113 wf_v59 (by bm_strips4 CFSG.KC.BM.P5AW5_4.c_v115 69)]

end CFSG.LeanEval.Ore.P5AW5_4
