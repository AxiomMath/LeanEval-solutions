module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AW1.Regs

public section

namespace CFSG.LeanEval.Ore.P5AW1

open CFSG.KC.BM CFSG.KC.BM.P5AW1

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- `X * C = C * X * G` for the certified matrices. -/
theorem facts : stripMat v122 * stripMat v172 = stripMat v172 * stripMat v122 * stripMat v51 := by
  rw [mul1 (C := v173) wf_v122 wf_v172 (by bm_strips4 CFSG.KC.BM.P5AW1.c_v173 69),
    ← mul1 (C := v173) wf_v174 wf_v51 (by bm_strips4 CFSG.KC.BM.P5AW1.c_fin 69), mul1 (C := v174) wf_v172 wf_v122 (by bm_strips4 CFSG.KC.BM.P5AW1.c_v174 69)]

end CFSG.LeanEval.Ore.P5AW1
