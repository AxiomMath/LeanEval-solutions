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
public import LeanEval.Ore.Sporadic.B.P3A.GT10C0
public import LeanEval.Ore.Sporadic.B.P3A.GT10C1
public import LeanEval.Ore.Sporadic.B.P3A.GT10W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u10 : bMat (wordProd (img2 gC gD) gTU10) = stripMat TU10_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU10 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU10_2 | 3 => stripMat TU10_3 | 4 => stripMat TU10_4 | 5 => stripMat TU10_5 | 6 => stripMat TU10_6 | 7 => stripMat TU10_7 | 8 => stripMat TU10_8 | 9 => stripMat TU10_9 | 10 => stripMat TU10_10 | 11 => stripMat TU10_11 | 12 => stripMat TU10_12 | 13 => stripMat TU10_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gTU10).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_2 69)).symm
  · exact (mul1 wf_TU10_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_3 69)).symm
  · exact (mul1 wf_TU10_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_4 69)).symm
  · exact (mul1 wf_TU10_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_5 69)).symm
  · exact (mul1 wf_TU10_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_6 69)).symm
  · exact (mul1 wf_TU10_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_7 69)).symm
  · exact (mul1 wf_TU10_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_8 69)).symm
  · exact (mul1 wf_TU10_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_9 69)).symm
  · exact (mul1 wf_TU10_9 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_10 69)).symm
  · exact (mul1 wf_TU10_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_11 69)).symm
  · exact (mul1 wf_TU10_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_12 69)).symm
  · exact (mul1 wf_TU10_12 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU10_13 69)).symm

theorem wp_v10 : bMat (wordProd (img2 gC gD) gTV10) = stripMat TV10_6 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV10 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV10_2 | 3 => stripMat TV10_3 | 4 => stripMat TV10_4 | 5 => stripMat TV10_5 | 6 => stripMat TV10_6 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 6 := by
    have : (gTV10).length = 6 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV10_2 69)).symm
  · exact (mul1 wf_TV10_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV10_3 69)).symm
  · exact (mul1 wf_TV10_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV10_4 69)).symm
  · exact (mul1 wf_TV10_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV10_5 69)).symm
  · exact (mul1 wf_TV10_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV10_6 69)).symm

theorem pw_u10 : stripMat PU10_a0 = stripMat TU10_13 ^ 6 := by
  have p_TU10_13 : stripMat TU10_13 = stripMat TU10_13 ^ 1 := (pow_one _).symm
  have p_PU10_q1 : stripMat PU10_q1 = stripMat TU10_13 ^ 2 := by
    rw [← mul1 (C := PU10_q1) wf_TU10_13 wf_TU10_13 (by bm_strips4 CFSG.KC.BM.P3A.c_PU10_q1 69), sq]
  have p_PU10_q2 : stripMat PU10_q2 = stripMat TU10_13 ^ 4 := by
    rw [← mul1 (C := PU10_q2) wf_PU10_q1 wf_PU10_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU10_q2 69), p_PU10_q1, ← pow_add]
  have p_PU10_a0 : stripMat PU10_a0 = stripMat TU10_13 ^ 6 := by
    rw [← mul1 (C := PU10_a0) wf_PU10_q1 wf_PU10_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU10_a0 69), p_PU10_q1, p_PU10_q2, ← pow_add]
  exact p_PU10_a0

theorem pw_v10 : stripMat PV10_a2 = stripMat TV10_6 ^ 15 := by
  have p_TV10_6 : stripMat TV10_6 = stripMat TV10_6 ^ 1 := (pow_one _).symm
  have p_PV10_q1 : stripMat PV10_q1 = stripMat TV10_6 ^ 2 := by
    rw [← mul1 (C := PV10_q1) wf_TV10_6 wf_TV10_6 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_q1 69), sq]
  have p_PV10_q2 : stripMat PV10_q2 = stripMat TV10_6 ^ 4 := by
    rw [← mul1 (C := PV10_q2) wf_PV10_q1 wf_PV10_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_q2 69), p_PV10_q1, ← pow_add]
  have p_PV10_q3 : stripMat PV10_q3 = stripMat TV10_6 ^ 8 := by
    rw [← mul1 (C := PV10_q3) wf_PV10_q2 wf_PV10_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_q3 69), p_PV10_q2, ← pow_add]
  have p_PV10_a0 : stripMat PV10_a0 = stripMat TV10_6 ^ 3 := by
    rw [← mul1 (C := PV10_a0) wf_TV10_6 wf_PV10_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_a0 69), p_PV10_q1, ← pow_succ']
  have p_PV10_a1 : stripMat PV10_a1 = stripMat TV10_6 ^ 7 := by
    rw [← mul1 (C := PV10_a1) wf_PV10_a0 wf_PV10_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_a1 69), p_PV10_a0, p_PV10_q2, ← pow_add]
  have p_PV10_a2 : stripMat PV10_a2 = stripMat TV10_6 ^ 15 := by
    rw [← mul1 (C := PV10_a2) wf_PV10_a1 wf_PV10_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV10_a2 69), p_PV10_a1, p_PV10_q3, ← pow_add]
  exact p_PV10_a2

theorem tq_10 : bMat (treeQ' gC gD (gTU10, 6, gTV10, 15)) = stripMat QG10 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u10, wp_v10, ← pw_u10, ← pw_v10]
  exact mul1 (C := QG10) wf_PU10_a0 wf_PV10_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG10 69) 

theorem tq_eq_10 : stripMat QG10 = stripMat Q_2f :=
  cancel_A1 (by rw [mul1 (C := QGA10) wf_QG10 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA10 69)]; exact (mul1 (C := QGA10) wf_Q_2f CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA10 69)).symm)

theorem reg_q_10 : regS 700 = treeQ' gC gD (gTU10, 6, gTV10, 15) := by
  apply bMat_injective
  rw [tq_10, tq_eq_10]
  exact vR_Q_2f

end CFSG.LeanEval.Ore.P3AG
