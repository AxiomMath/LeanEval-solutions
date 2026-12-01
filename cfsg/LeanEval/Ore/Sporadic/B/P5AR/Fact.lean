module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AR.Regs
public import LeanEval.Ore.Sporadic.B.P5AR.Wf
public import LeanEval.Ore.Sporadic.B.P5AR.FCheck

public section

namespace CFSG.LeanEval.Ore.P5AR

open CFSG.KC.BM CFSG.KC.BM.P5AR

set_option maxRecDepth 100000

/-- the two matrices `LL = q A q⁻¹` and `WW = w1(A, B)` coincide. -/
theorem facts : stripMat LL = stripMat WW := by
  have h : AllStrips [] WW LL := by bm_strips4 CFSG.KC.BM.P5AREq.c_eq 69
  simpa using (stripMat_mul_of_allStrips (Ws := []) (by simp) wf_WW h).symm

end CFSG.LeanEval.Ore.P5AR
