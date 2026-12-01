module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5ANn.Regs
public import LeanEval.Ore.Sporadic.B.P5ANn.Wf
public import LeanEval.Ore.Sporadic.B.P5ANn.FCheck

public section

namespace CFSG.LeanEval.Ore.P5ANn

open CFSG.KC.BM CFSG.KC.BM.P5ANn

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat N * stripMat T = stripMat T ^ 2 * stripMat N ∧
    stripMat N * stripMat A = stripMat A * stripMat N ∧
    stripMat N * stripMat B = stripMat B * stripMat N := by
  have e2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.P5ANn.c_T2 69)), sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2, (mul1 (C := NT) wf_N wf_T (by bm_strips4 CFSG.KC.BM.P5ANn.c_NT 69)), (mul1 (C := NT) wf_T2 wf_N (by bm_strips4 CFSG.KC.BM.P5ANn.c_e1 69))]
  · rw [(mul1 (C := NA) wf_N wf_A (by bm_strips4 CFSG.KC.BM.P5ANn.c_NA 69)), (mul1 (C := NA) wf_A wf_N (by bm_strips4 CFSG.KC.BM.P5ANn.c_e2 69))]
  · rw [(mul1 (C := NB) wf_N wf_B (by bm_strips4 CFSG.KC.BM.P5ANn.c_NB 69)), (mul1 (C := NB) wf_B wf_N (by bm_strips4 CFSG.KC.BM.P5ANn.c_e3 69))]

theorem facts_Q : stripMat N * stripMat v65 = stripMat v65 * stripMat N := by
  rw [(mul1 (C := NQ) wf_N wf_v65 (by bm_strips4 CFSG.KC.BM.P5ANn.c_NQ 69)),
    (mul1 (C := NQ) wf_v65 wf_N (by bm_strips4 CFSG.KC.BM.P5ANn.c_e4 69))]

end CFSG.LeanEval.Ore.P5ANn
