module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AQ.Regs
public import LeanEval.Ore.Sporadic.B.P5AQ.Wf
public import LeanEval.Ore.Sporadic.B.P5AQ.FCheck

public section

namespace CFSG.LeanEval.Ore.P5AQ

open CFSG.KC.BM CFSG.KC.BM.P5AQ

set_option maxRecDepth 100000

/-- the two matrices `LL = q B q⁻¹` and `WW = w2(A, B)` coincide. -/
theorem facts : stripMat LL = stripMat WW := by
  have h : AllStrips [] WW LL := by bm_strips4 CFSG.KC.BM.P5AQEq.c_eq 69
  simpa using (stripMat_mul_of_allStrips (Ws := []) (by simp) wf_WW h).symm

end CFSG.LeanEval.Ore.P5AQ
