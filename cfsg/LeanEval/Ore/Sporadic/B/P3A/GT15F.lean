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
public import LeanEval.Ore.Sporadic.B.P3A.GT15C0
public import LeanEval.Ore.Sporadic.B.P3A.GT15C1
public import LeanEval.Ore.Sporadic.B.P3A.GT15W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u15 : bMat (wordProd (img2 gC gD) gTU15) = stripMat TU15_11 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU15 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU15_2 | 3 => stripMat TU15_3 | 4 => stripMat TU15_4 | 5 => stripMat TU15_5 | 6 => stripMat TU15_6 | 7 => stripMat TU15_7 | 8 => stripMat TU15_8 | 9 => stripMat TU15_9 | 10 => stripMat TU15_10 | 11 => stripMat TU15_11 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 11 := by
    have : (gTU15).length = 11 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_2 69)).symm
  · exact (mul1 wf_TU15_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_3 69)).symm
  · exact (mul1 wf_TU15_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_4 69)).symm
  · exact (mul1 wf_TU15_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_5 69)).symm
  · exact (mul1 wf_TU15_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_6 69)).symm
  · exact (mul1 wf_TU15_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_7 69)).symm
  · exact (mul1 wf_TU15_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_8 69)).symm
  · exact (mul1 wf_TU15_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_9 69)).symm
  · exact (mul1 wf_TU15_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_10 69)).symm
  · exact (mul1 wf_TU15_10 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU15_11 69)).symm

theorem wp_v15 : bMat (wordProd (img2 gC gD) gTV15) = stripMat TV15_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV15 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV15_2 | 3 => stripMat TV15_3 | 4 => stripMat TV15_4 | 5 => stripMat TV15_5 | 6 => stripMat TV15_6 | 7 => stripMat TV15_7 | 8 => stripMat TV15_8 | 9 => stripMat TV15_9 | 10 => stripMat TV15_10 | 11 => stripMat TV15_11 | 12 => stripMat TV15_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV15).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_2 69)).symm
  · exact (mul1 wf_TV15_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_3 69)).symm
  · exact (mul1 wf_TV15_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_4 69)).symm
  · exact (mul1 wf_TV15_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_5 69)).symm
  · exact (mul1 wf_TV15_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_6 69)).symm
  · exact (mul1 wf_TV15_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_7 69)).symm
  · exact (mul1 wf_TV15_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_8 69)).symm
  · exact (mul1 wf_TV15_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_9 69)).symm
  · exact (mul1 wf_TV15_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_10 69)).symm
  · exact (mul1 wf_TV15_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_11 69)).symm
  · exact (mul1 wf_TV15_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV15_12 69)).symm

theorem pw_u15 : stripMat PU15_a0 = stripMat TU15_11 ^ 6 := by
  have p_TU15_11 : stripMat TU15_11 = stripMat TU15_11 ^ 1 := (pow_one _).symm
  have p_PU15_q1 : stripMat PU15_q1 = stripMat TU15_11 ^ 2 := by
    rw [← mul1 (C := PU15_q1) wf_TU15_11 wf_TU15_11 (by bm_strips4 CFSG.KC.BM.P3A.c_PU15_q1 69), sq]
  have p_PU15_q2 : stripMat PU15_q2 = stripMat TU15_11 ^ 4 := by
    rw [← mul1 (C := PU15_q2) wf_PU15_q1 wf_PU15_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU15_q2 69), p_PU15_q1, ← pow_add]
  have p_PU15_a0 : stripMat PU15_a0 = stripMat TU15_11 ^ 6 := by
    rw [← mul1 (C := PU15_a0) wf_PU15_q1 wf_PU15_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU15_a0 69), p_PU15_q1, p_PU15_q2, ← pow_add]
  exact p_PU15_a0

theorem pw_v15 : stripMat PV15_a0 = stripMat TV15_12 ^ 3 := by
  have p_TV15_12 : stripMat TV15_12 = stripMat TV15_12 ^ 1 := (pow_one _).symm
  have p_PV15_q1 : stripMat PV15_q1 = stripMat TV15_12 ^ 2 := by
    rw [← mul1 (C := PV15_q1) wf_TV15_12 wf_TV15_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PV15_q1 69), sq]
  have p_PV15_a0 : stripMat PV15_a0 = stripMat TV15_12 ^ 3 := by
    rw [← mul1 (C := PV15_a0) wf_TV15_12 wf_PV15_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV15_a0 69), p_PV15_q1, ← pow_succ']
  exact p_PV15_a0

theorem tq_15 : bMat (treeQ' gC gD (gTU15, 6, gTV15, 3)) = stripMat QG15 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u15, wp_v15, ← pw_u15, ← pw_v15]
  exact mul1 (C := QG15) wf_PU15_a0 wf_PV15_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG15 69) 

theorem tq_eq_15 : stripMat QG15 = stripMat Q_10e :=
  cancel_A1 (by rw [mul1 (C := QGA15) wf_QG15 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA15 69)]; exact (mul1 (C := QGA15) wf_Q_10e CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA15 69)).symm)

theorem reg_q_15 : regS 960 = treeQ' gC gD (gTU15, 6, gTV15, 3) := by
  apply bMat_injective
  rw [tq_15, tq_eq_15]
  exact vR_Q_10e

end CFSG.LeanEval.Ore.P3AG
