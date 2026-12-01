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
public import LeanEval.Ore.Sporadic.B.P3A.GT7C0
public import LeanEval.Ore.Sporadic.B.P3A.GT7C1
public import LeanEval.Ore.Sporadic.B.P3A.GT7W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u7 : bMat (wordProd (img2 gC gD) gTU7) = stripMat TU7_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU7 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU7_2 | 3 => stripMat TU7_3 | 4 => stripMat TU7_4 | 5 => stripMat TU7_5 | 6 => stripMat TU7_6 | 7 => stripMat TU7_7 | 8 => stripMat TU7_8 | 9 => stripMat TU7_9 | 10 => stripMat TU7_10 | 11 => stripMat TU7_11 | 12 => stripMat TU7_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTU7).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_2 69)).symm
  · exact (mul1 wf_TU7_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_3 69)).symm
  · exact (mul1 wf_TU7_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_4 69)).symm
  · exact (mul1 wf_TU7_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_5 69)).symm
  · exact (mul1 wf_TU7_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_6 69)).symm
  · exact (mul1 wf_TU7_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_7 69)).symm
  · exact (mul1 wf_TU7_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_8 69)).symm
  · exact (mul1 wf_TU7_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_9 69)).symm
  · exact (mul1 wf_TU7_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_10 69)).symm
  · exact (mul1 wf_TU7_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_11 69)).symm
  · exact (mul1 wf_TU7_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU7_12 69)).symm

theorem wp_v7 : bMat (wordProd (img2 gC gD) gTV7) = stripMat TV7_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV7 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TV7_2 | 3 => stripMat TV7_3 | 4 => stripMat TV7_4 | 5 => stripMat TV7_5 | 6 => stripMat TV7_6 | 7 => stripMat TV7_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTV7).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_2 69)).symm
  · exact (mul1 wf_TV7_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_3 69)).symm
  · exact (mul1 wf_TV7_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_4 69)).symm
  · exact (mul1 wf_TV7_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_5 69)).symm
  · exact (mul1 wf_TV7_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_6 69)).symm
  · exact (mul1 wf_TV7_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV7_7 69)).symm

theorem pw_u7 : stripMat PU7_a0 = stripMat TU7_12 ^ 12 := by
  have p_TU7_12 : stripMat TU7_12 = stripMat TU7_12 ^ 1 := (pow_one _).symm
  have p_PU7_q1 : stripMat PU7_q1 = stripMat TU7_12 ^ 2 := by
    rw [← mul1 (C := PU7_q1) wf_TU7_12 wf_TU7_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PU7_q1 69), sq]
  have p_PU7_q2 : stripMat PU7_q2 = stripMat TU7_12 ^ 4 := by
    rw [← mul1 (C := PU7_q2) wf_PU7_q1 wf_PU7_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU7_q2 69), p_PU7_q1, ← pow_add]
  have p_PU7_q3 : stripMat PU7_q3 = stripMat TU7_12 ^ 8 := by
    rw [← mul1 (C := PU7_q3) wf_PU7_q2 wf_PU7_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU7_q3 69), p_PU7_q2, ← pow_add]
  have p_PU7_a0 : stripMat PU7_a0 = stripMat TU7_12 ^ 12 := by
    rw [← mul1 (C := PU7_a0) wf_PU7_q2 wf_PU7_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PU7_a0 69), p_PU7_q2, p_PU7_q3, ← pow_add]
  exact p_PU7_a0

theorem pw_v7 : stripMat PV7_a2 = stripMat TV7_7 ^ 15 := by
  have p_TV7_7 : stripMat TV7_7 = stripMat TV7_7 ^ 1 := (pow_one _).symm
  have p_PV7_q1 : stripMat PV7_q1 = stripMat TV7_7 ^ 2 := by
    rw [← mul1 (C := PV7_q1) wf_TV7_7 wf_TV7_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_q1 69), sq]
  have p_PV7_q2 : stripMat PV7_q2 = stripMat TV7_7 ^ 4 := by
    rw [← mul1 (C := PV7_q2) wf_PV7_q1 wf_PV7_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_q2 69), p_PV7_q1, ← pow_add]
  have p_PV7_q3 : stripMat PV7_q3 = stripMat TV7_7 ^ 8 := by
    rw [← mul1 (C := PV7_q3) wf_PV7_q2 wf_PV7_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_q3 69), p_PV7_q2, ← pow_add]
  have p_PV7_a0 : stripMat PV7_a0 = stripMat TV7_7 ^ 3 := by
    rw [← mul1 (C := PV7_a0) wf_TV7_7 wf_PV7_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_a0 69), p_PV7_q1, ← pow_succ']
  have p_PV7_a1 : stripMat PV7_a1 = stripMat TV7_7 ^ 7 := by
    rw [← mul1 (C := PV7_a1) wf_PV7_a0 wf_PV7_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_a1 69), p_PV7_a0, p_PV7_q2, ← pow_add]
  have p_PV7_a2 : stripMat PV7_a2 = stripMat TV7_7 ^ 15 := by
    rw [← mul1 (C := PV7_a2) wf_PV7_a1 wf_PV7_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV7_a2 69), p_PV7_a1, p_PV7_q3, ← pow_add]
  exact p_PV7_a2

theorem tq_7 : bMat (treeQ' gC gD (gTU7, 12, gTV7, 15)) = stripMat QG7 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u7, wp_v7, ← pw_u7, ← pw_v7]
  exact mul1 (C := QG7) wf_PU7_a0 wf_PV7_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG7 69) 

theorem tq_eq_7 : stripMat QG7 = stripMat Q_8f :=
  cancel_A1 (by rw [mul1 (C := QGA7) wf_QG7 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA7 69)]; exact (mul1 (C := QGA7) wf_Q_8f CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA7 69)).symm)

theorem reg_q_7 : regS 565 = treeQ' gC gD (gTU7, 12, gTV7, 15) := by
  apply bMat_injective
  rw [tq_7, tq_eq_7]
  exact vR_Q_8f

end CFSG.LeanEval.Ore.P3AG
