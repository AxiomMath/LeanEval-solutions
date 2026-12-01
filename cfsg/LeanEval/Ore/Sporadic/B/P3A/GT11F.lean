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
public import LeanEval.Ore.Sporadic.B.P3A.GT11C0
public import LeanEval.Ore.Sporadic.B.P3A.GT11C1
public import LeanEval.Ore.Sporadic.B.P3A.GT11W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u11 : bMat (wordProd (img2 gC gD) gTU11) = stripMat TU11_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU11 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU11_2 | 3 => stripMat TU11_3 | 4 => stripMat TU11_4 | 5 => stripMat TU11_5 | 6 => stripMat TU11_6 | 7 => stripMat TU11_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU11).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_2 69)).symm
  · exact (mul1 wf_TU11_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_3 69)).symm
  · exact (mul1 wf_TU11_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_4 69)).symm
  · exact (mul1 wf_TU11_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_5 69)).symm
  · exact (mul1 wf_TU11_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_6 69)).symm
  · exact (mul1 wf_TU11_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU11_7 69)).symm

theorem wp_v11 : bMat (wordProd (img2 gC gD) gTV11) = stripMat TV11_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV11 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV11_2 | 3 => stripMat TV11_3 | 4 => stripMat TV11_4 | 5 => stripMat TV11_5 | 6 => stripMat TV11_6 | 7 => stripMat TV11_7 | 8 => stripMat TV11_8 | 9 => stripMat TV11_9 | 10 => stripMat TV11_10 | 11 => stripMat TV11_11 | 12 => stripMat TV11_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV11).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_2 69)).symm
  · exact (mul1 wf_TV11_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_3 69)).symm
  · exact (mul1 wf_TV11_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_4 69)).symm
  · exact (mul1 wf_TV11_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_5 69)).symm
  · exact (mul1 wf_TV11_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_6 69)).symm
  · exact (mul1 wf_TV11_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_7 69)).symm
  · exact (mul1 wf_TV11_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_8 69)).symm
  · exact (mul1 wf_TV11_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_9 69)).symm
  · exact (mul1 wf_TV11_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_10 69)).symm
  · exact (mul1 wf_TV11_10 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_11 69)).symm
  · exact (mul1 wf_TV11_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV11_12 69)).symm

theorem pw_u11 : stripMat PU11_a0 = stripMat TU11_7 ^ 6 := by
  have p_TU11_7 : stripMat TU11_7 = stripMat TU11_7 ^ 1 := (pow_one _).symm
  have p_PU11_q1 : stripMat PU11_q1 = stripMat TU11_7 ^ 2 := by
    rw [← mul1 (C := PU11_q1) wf_TU11_7 wf_TU11_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU11_q1 69), sq]
  have p_PU11_q2 : stripMat PU11_q2 = stripMat TU11_7 ^ 4 := by
    rw [← mul1 (C := PU11_q2) wf_PU11_q1 wf_PU11_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU11_q2 69), p_PU11_q1, ← pow_add]
  have p_PU11_a0 : stripMat PU11_a0 = stripMat TU11_7 ^ 6 := by
    rw [← mul1 (C := PU11_a0) wf_PU11_q1 wf_PU11_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU11_a0 69), p_PU11_q1, p_PU11_q2, ← pow_add]
  exact p_PU11_a0

theorem pw_v11 : stripMat PV11_a1 = stripMat TV11_12 ^ 7 := by
  have p_TV11_12 : stripMat TV11_12 = stripMat TV11_12 ^ 1 := (pow_one _).symm
  have p_PV11_q1 : stripMat PV11_q1 = stripMat TV11_12 ^ 2 := by
    rw [← mul1 (C := PV11_q1) wf_TV11_12 wf_TV11_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PV11_q1 69), sq]
  have p_PV11_q2 : stripMat PV11_q2 = stripMat TV11_12 ^ 4 := by
    rw [← mul1 (C := PV11_q2) wf_PV11_q1 wf_PV11_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV11_q2 69), p_PV11_q1, ← pow_add]
  have p_PV11_a0 : stripMat PV11_a0 = stripMat TV11_12 ^ 3 := by
    rw [← mul1 (C := PV11_a0) wf_TV11_12 wf_PV11_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV11_a0 69), p_PV11_q1, ← pow_succ']
  have p_PV11_a1 : stripMat PV11_a1 = stripMat TV11_12 ^ 7 := by
    rw [← mul1 (C := PV11_a1) wf_PV11_a0 wf_PV11_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV11_a1 69), p_PV11_a0, p_PV11_q2, ← pow_add]
  exact p_PV11_a1

theorem tq_11 : bMat (treeQ' gC gD (gTU11, 6, gTV11, 7)) = stripMat QG11 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u11, wp_v11, ← pw_u11, ← pw_v11]
  exact mul1 (C := QG11) wf_PU11_a0 wf_PV11_a1 (by bm_strips4 CFSG.KC.BM.P3A.c_QG11 69) 

theorem tq_eq_11 : stripMat QG11 = stripMat Q_4j :=
  cancel_A1 (by rw [mul1 (C := QGA11) wf_QG11 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA11 69)]; exact (mul1 (C := QGA11) wf_Q_4j CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA11 69)).symm)

theorem reg_q_11 : regS 751 = treeQ' gC gD (gTU11, 6, gTV11, 7) := by
  apply bMat_injective
  rw [tq_11, tq_eq_11]
  exact vR_Q_4j

end CFSG.LeanEval.Ore.P3AG
