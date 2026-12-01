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
public import LeanEval.Ore.Sporadic.B.P3A.GT6C0
public import LeanEval.Ore.Sporadic.B.P3A.GT6C1
public import LeanEval.Ore.Sporadic.B.P3A.GT6W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u6 : bMat (wordProd (img2 gC gD) gTU6) = stripMat TU6_11 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU6 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU6_2 | 3 => stripMat TU6_3 | 4 => stripMat TU6_4 | 5 => stripMat TU6_5 | 6 => stripMat TU6_6 | 7 => stripMat TU6_7 | 8 => stripMat TU6_8 | 9 => stripMat TU6_9 | 10 => stripMat TU6_10 | 11 => stripMat TU6_11 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 11 := by
    have : (gTU6).length = 11 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_2 69)).symm
  · exact (mul1 wf_TU6_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_3 69)).symm
  · exact (mul1 wf_TU6_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_4 69)).symm
  · exact (mul1 wf_TU6_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_5 69)).symm
  · exact (mul1 wf_TU6_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_6 69)).symm
  · exact (mul1 wf_TU6_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_7 69)).symm
  · exact (mul1 wf_TU6_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_8 69)).symm
  · exact (mul1 wf_TU6_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_9 69)).symm
  · exact (mul1 wf_TU6_9 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_10 69)).symm
  · exact (mul1 wf_TU6_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU6_11 69)).symm

theorem wp_v6 : bMat (wordProd (img2 gC gD) gTV6) = stripMat TV6_14 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV6 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV6_2 | 3 => stripMat TV6_3 | 4 => stripMat TV6_4 | 5 => stripMat TV6_5 | 6 => stripMat TV6_6 | 7 => stripMat TV6_7 | 8 => stripMat TV6_8 | 9 => stripMat TV6_9 | 10 => stripMat TV6_10 | 11 => stripMat TV6_11 | 12 => stripMat TV6_12 | 13 => stripMat TV6_13 | 14 => stripMat TV6_14 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 14 := by
    have : (gTV6).length = 14 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_2 69)).symm
  · exact (mul1 wf_TV6_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_3 69)).symm
  · exact (mul1 wf_TV6_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_4 69)).symm
  · exact (mul1 wf_TV6_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_5 69)).symm
  · exact (mul1 wf_TV6_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_6 69)).symm
  · exact (mul1 wf_TV6_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_7 69)).symm
  · exact (mul1 wf_TV6_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_8 69)).symm
  · exact (mul1 wf_TV6_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_9 69)).symm
  · exact (mul1 wf_TV6_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_10 69)).symm
  · exact (mul1 wf_TV6_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_11 69)).symm
  · exact (mul1 wf_TV6_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_12 69)).symm
  · exact (mul1 wf_TV6_12 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_13 69)).symm
  · exact (mul1 wf_TV6_13 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV6_14 69)).symm

theorem pw_u6 : stripMat PU6_q2 = stripMat TU6_11 ^ 4 := by
  have p_TU6_11 : stripMat TU6_11 = stripMat TU6_11 ^ 1 := (pow_one _).symm
  have p_PU6_q1 : stripMat PU6_q1 = stripMat TU6_11 ^ 2 := by
    rw [← mul1 (C := PU6_q1) wf_TU6_11 wf_TU6_11 (by bm_strips4 CFSG.KC.BM.P3A.c_PU6_q1 69), sq]
  have p_PU6_q2 : stripMat PU6_q2 = stripMat TU6_11 ^ 4 := by
    rw [← mul1 (C := PU6_q2) wf_PU6_q1 wf_PU6_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU6_q2 69), p_PU6_q1, ← pow_add]
  exact p_PU6_q2

theorem pw_v6 : stripMat PV6_a0 = stripMat TV6_14 ^ 5 := by
  have p_TV6_14 : stripMat TV6_14 = stripMat TV6_14 ^ 1 := (pow_one _).symm
  have p_PV6_q1 : stripMat PV6_q1 = stripMat TV6_14 ^ 2 := by
    rw [← mul1 (C := PV6_q1) wf_TV6_14 wf_TV6_14 (by bm_strips4 CFSG.KC.BM.P3A.c_PV6_q1 69), sq]
  have p_PV6_q2 : stripMat PV6_q2 = stripMat TV6_14 ^ 4 := by
    rw [← mul1 (C := PV6_q2) wf_PV6_q1 wf_PV6_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV6_q2 69), p_PV6_q1, ← pow_add]
  have p_PV6_a0 : stripMat PV6_a0 = stripMat TV6_14 ^ 5 := by
    rw [← mul1 (C := PV6_a0) wf_TV6_14 wf_PV6_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV6_a0 69), p_PV6_q2, ← pow_succ']
  exact p_PV6_a0

theorem tq_6 : bMat (treeQ' gC gD (gTU6, 4, gTV6, 5)) = stripMat QG6 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u6, wp_v6, ← pw_u6, ← pw_v6]
  exact mul1 (C := QG6) wf_PU6_q2 wf_PV6_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG6 69) 

theorem tq_eq_6 : stripMat QG6 = stripMat Q_8e :=
  cancel_A1 (by rw [mul1 (C := QGA6) wf_QG6 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA6 69)]; exact (mul1 (C := QGA6) wf_Q_8e CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA6 69)).symm)

theorem reg_q_6 : regS 518 = treeQ' gC gD (gTU6, 4, gTV6, 5) := by
  apply bMat_injective
  rw [tq_6, tq_eq_6]
  exact vR_Q_8e

end CFSG.LeanEval.Ore.P3AG
