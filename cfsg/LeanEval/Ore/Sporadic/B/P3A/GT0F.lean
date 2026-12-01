module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Glue
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.GT0C0
public import LeanEval.Ore.Sporadic.B.P3A.GT0C1
public import LeanEval.Ore.Sporadic.B.P3A.GT0W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u0 : bMat (wordProd (img2 gC gD) gTU0) = stripMat TU0_8 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU0 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU0_2 | 3 => stripMat TU0_3 | 4 => stripMat TU0_4 | 5 => stripMat TU0_5 | 6 => stripMat TU0_6 | 7 => stripMat TU0_7 | 8 => stripMat TU0_8 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 8 := by
    have : (gTU0).length = 8 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_2 69)).symm
  · exact (mul1 wf_TU0_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_3 69)).symm
  · exact (mul1 wf_TU0_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_4 69)).symm
  · exact (mul1 wf_TU0_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_5 69)).symm
  · exact (mul1 wf_TU0_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_6 69)).symm
  · exact (mul1 wf_TU0_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_7 69)).symm
  · exact (mul1 wf_TU0_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU0_8 69)).symm

theorem wp_v0 : bMat (wordProd (img2 gC gD) gTV0) = stripMat TV0_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV0 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV0_2 | 3 => stripMat TV0_3 | 4 => stripMat TV0_4 | 5 => stripMat TV0_5 | 6 => stripMat TV0_6 | 7 => stripMat TV0_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTV0).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_2 69)).symm
  · exact (mul1 wf_TV0_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_3 69)).symm
  · exact (mul1 wf_TV0_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_4 69)).symm
  · exact (mul1 wf_TV0_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_5 69)).symm
  · exact (mul1 wf_TV0_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_6 69)).symm
  · exact (mul1 wf_TV0_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV0_7 69)).symm

theorem pw_u0 : stripMat PU0_q2 = stripMat TU0_8 ^ 4 := by
  have p_TU0_8 : stripMat TU0_8 = stripMat TU0_8 ^ 1 := (pow_one _).symm
  have p_PU0_q1 : stripMat PU0_q1 = stripMat TU0_8 ^ 2 := by
    rw [← mul1 (C := PU0_q1) wf_TU0_8 wf_TU0_8 (by bm_strips4 CFSG.KC.BM.P3A.c_PU0_q1 69), sq]
  have p_PU0_q2 : stripMat PU0_q2 = stripMat TU0_8 ^ 4 := by
    rw [← mul1 (C := PU0_q2) wf_PU0_q1 wf_PU0_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU0_q2 69), p_PU0_q1, ← pow_add]
  exact p_PU0_q2

theorem pw_v0 : stripMat PV0_a2 = stripMat TV0_7 ^ 15 := by
  have p_TV0_7 : stripMat TV0_7 = stripMat TV0_7 ^ 1 := (pow_one _).symm
  have p_PV0_q1 : stripMat PV0_q1 = stripMat TV0_7 ^ 2 := by
    rw [← mul1 (C := PV0_q1) wf_TV0_7 wf_TV0_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_q1 69), sq]
  have p_PV0_q2 : stripMat PV0_q2 = stripMat TV0_7 ^ 4 := by
    rw [← mul1 (C := PV0_q2) wf_PV0_q1 wf_PV0_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_q2 69), p_PV0_q1, ← pow_add]
  have p_PV0_q3 : stripMat PV0_q3 = stripMat TV0_7 ^ 8 := by
    rw [← mul1 (C := PV0_q3) wf_PV0_q2 wf_PV0_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_q3 69), p_PV0_q2, ← pow_add]
  have p_PV0_a0 : stripMat PV0_a0 = stripMat TV0_7 ^ 3 := by
    rw [← mul1 (C := PV0_a0) wf_TV0_7 wf_PV0_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_a0 69), p_PV0_q1, ← pow_succ']
  have p_PV0_a1 : stripMat PV0_a1 = stripMat TV0_7 ^ 7 := by
    rw [← mul1 (C := PV0_a1) wf_PV0_a0 wf_PV0_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_a1 69), p_PV0_a0, p_PV0_q2, ← pow_add]
  have p_PV0_a2 : stripMat PV0_a2 = stripMat TV0_7 ^ 15 := by
    rw [← mul1 (C := PV0_a2) wf_PV0_a1 wf_PV0_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV0_a2 69), p_PV0_a1, p_PV0_q3, ← pow_add]
  exact p_PV0_a2

theorem tq_0 : bMat (treeQ' gC gD (gTU0, 4, gTV0, 15)) = stripMat QG0 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u0, wp_v0, ← pw_u0, ← pw_v0]
  exact mul1 (C := QG0) wf_PU0_q2 wf_PV0_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG0 69) 

theorem tq_eq_0 : stripMat QG0 = stripMat Q_4f :=
  cancel_A1 (by rw [mul1 (C := QGA0) wf_QG0 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA0 69)]; exact (mul1 (C := QGA0) wf_Q_4f CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA0 69)).symm)

theorem reg_q_0 : regS 211 = treeQ' gC gD (gTU0, 4, gTV0, 15) := by
  apply bMat_injective
  rw [tq_0, tq_eq_0]
  exact vR_Q_4f

end CFSG.LeanEval.Ore.P3AG
