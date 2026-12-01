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
public import LeanEval.Ore.Sporadic.B.P3A.GT1C0
public import LeanEval.Ore.Sporadic.B.P3A.GT1C1
public import LeanEval.Ore.Sporadic.B.P3A.GT1W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u1 : bMat (wordProd (img2 gC gD) gTU1) = stripMat TU1_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU1 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU1_2 | 3 => stripMat TU1_3 | 4 => stripMat TU1_4 | 5 => stripMat TU1_5 | 6 => stripMat TU1_6 | 7 => stripMat TU1_7 | 8 => stripMat TU1_8 | 9 => stripMat TU1_9 | 10 => stripMat TU1_10 | 11 => stripMat TU1_11 | 12 => stripMat TU1_12 | 13 => stripMat TU1_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gTU1).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_2 69)).symm
  · exact (mul1 wf_TU1_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_3 69)).symm
  · exact (mul1 wf_TU1_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_4 69)).symm
  · exact (mul1 wf_TU1_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_5 69)).symm
  · exact (mul1 wf_TU1_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_6 69)).symm
  · exact (mul1 wf_TU1_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_7 69)).symm
  · exact (mul1 wf_TU1_7 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_8 69)).symm
  · exact (mul1 wf_TU1_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_9 69)).symm
  · exact (mul1 wf_TU1_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_10 69)).symm
  · exact (mul1 wf_TU1_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_11 69)).symm
  · exact (mul1 wf_TU1_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_12 69)).symm
  · exact (mul1 wf_TU1_12 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU1_13 69)).symm

theorem wp_v1 : bMat (wordProd (img2 gC gD) gTV1) = stripMat TV1_14 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV1 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV1_2 | 3 => stripMat TV1_3 | 4 => stripMat TV1_4 | 5 => stripMat TV1_5 | 6 => stripMat TV1_6 | 7 => stripMat TV1_7 | 8 => stripMat TV1_8 | 9 => stripMat TV1_9 | 10 => stripMat TV1_10 | 11 => stripMat TV1_11 | 12 => stripMat TV1_12 | 13 => stripMat TV1_13 | 14 => stripMat TV1_14 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 14 := by
    have : (gTV1).length = 14 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_2 69)).symm
  · exact (mul1 wf_TV1_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_3 69)).symm
  · exact (mul1 wf_TV1_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_4 69)).symm
  · exact (mul1 wf_TV1_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_5 69)).symm
  · exact (mul1 wf_TV1_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_6 69)).symm
  · exact (mul1 wf_TV1_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_7 69)).symm
  · exact (mul1 wf_TV1_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_8 69)).symm
  · exact (mul1 wf_TV1_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_9 69)).symm
  · exact (mul1 wf_TV1_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_10 69)).symm
  · exact (mul1 wf_TV1_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_11 69)).symm
  · exact (mul1 wf_TV1_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_12 69)).symm
  · exact (mul1 wf_TV1_12 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_13 69)).symm
  · exact (mul1 wf_TV1_13 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV1_14 69)).symm

theorem pw_u1 : stripMat PU1_q1 = stripMat TU1_13 ^ 2 := by
  have p_TU1_13 : stripMat TU1_13 = stripMat TU1_13 ^ 1 := (pow_one _).symm
  have p_PU1_q1 : stripMat PU1_q1 = stripMat TU1_13 ^ 2 := by
    rw [← mul1 (C := PU1_q1) wf_TU1_13 wf_TU1_13 (by bm_strips4 CFSG.KC.BM.P3A.c_PU1_q1 69), sq]
  exact p_PU1_q1

theorem pw_v1 : stripMat PV1_a0 = stripMat TV1_14 ^ 5 := by
  have p_TV1_14 : stripMat TV1_14 = stripMat TV1_14 ^ 1 := (pow_one _).symm
  have p_PV1_q1 : stripMat PV1_q1 = stripMat TV1_14 ^ 2 := by
    rw [← mul1 (C := PV1_q1) wf_TV1_14 wf_TV1_14 (by bm_strips4 CFSG.KC.BM.P3A.c_PV1_q1 69), sq]
  have p_PV1_q2 : stripMat PV1_q2 = stripMat TV1_14 ^ 4 := by
    rw [← mul1 (C := PV1_q2) wf_PV1_q1 wf_PV1_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV1_q2 69), p_PV1_q1, ← pow_add]
  have p_PV1_a0 : stripMat PV1_a0 = stripMat TV1_14 ^ 5 := by
    rw [← mul1 (C := PV1_a0) wf_TV1_14 wf_PV1_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV1_a0 69), p_PV1_q2, ← pow_succ']
  exact p_PV1_a0

theorem tq_1 : bMat (treeQ' gC gD (gTU1, 2, gTV1, 5)) = stripMat QG1 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u1, wp_v1, ← pw_u1, ← pw_v1]
  exact mul1 (C := QG1) wf_PU1_q1 wf_PV1_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG1 69) 

theorem tq_eq_1 : stripMat QG1 = stripMat Q_4g :=
  cancel_A1 (by rw [mul1 (C := QGA1) wf_QG1 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA1 69)]; exact (mul1 (C := QGA1) wf_Q_4g CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA1 69)).symm)

theorem reg_q_1 : regS 266 = treeQ' gC gD (gTU1, 2, gTV1, 5) := by
  apply bMat_injective
  rw [tq_1, tq_eq_1]
  exact vR_Q_4g

end CFSG.LeanEval.Ore.P3AG
