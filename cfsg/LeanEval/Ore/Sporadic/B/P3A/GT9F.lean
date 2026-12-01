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
public import LeanEval.Ore.Sporadic.B.P3A.GT9C0
public import LeanEval.Ore.Sporadic.B.P3A.GT9C1
public import LeanEval.Ore.Sporadic.B.P3A.GT9W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u9 : bMat (wordProd (img2 gC gD) gTU9) = stripMat TU9_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU9 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU9_2 | 3 => stripMat TU9_3 | 4 => stripMat TU9_4 | 5 => stripMat TU9_5 | 6 => stripMat TU9_6 | 7 => stripMat TU9_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU9).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_2 69)).symm
  · exact (mul1 wf_TU9_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_3 69)).symm
  · exact (mul1 wf_TU9_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_4 69)).symm
  · exact (mul1 wf_TU9_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_5 69)).symm
  · exact (mul1 wf_TU9_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_6 69)).symm
  · exact (mul1 wf_TU9_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_7 69)).symm

theorem wp_v9 : bMat (wordProd (img2 gC gD) gTV9) = stripMat TV9_11 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV9 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU9_2 | 3 => stripMat TU9_3 | 4 => stripMat TU9_4 | 5 => stripMat TU9_5 | 6 => stripMat TV9_6 | 7 => stripMat TV9_7 | 8 => stripMat TV9_8 | 9 => stripMat TV9_9 | 10 => stripMat TV9_10 | 11 => stripMat TV9_11 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 11 := by
    have : (gTV9).length = 11 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_2 69)).symm
  · exact (mul1 wf_TU9_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_3 69)).symm
  · exact (mul1 wf_TU9_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_4 69)).symm
  · exact (mul1 wf_TU9_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU9_5 69)).symm
  · exact (mul1 wf_TU9_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_6 69)).symm
  · exact (mul1 wf_TV9_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_7 69)).symm
  · exact (mul1 wf_TV9_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_8 69)).symm
  · exact (mul1 wf_TV9_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_9 69)).symm
  · exact (mul1 wf_TV9_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_10 69)).symm
  · exact (mul1 wf_TV9_10 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV9_11 69)).symm

theorem pw_u9 : stripMat PU9_a0 = stripMat TU9_7 ^ 6 := by
  have p_TU9_7 : stripMat TU9_7 = stripMat TU9_7 ^ 1 := (pow_one _).symm
  have p_PU9_q1 : stripMat PU9_q1 = stripMat TU9_7 ^ 2 := by
    rw [← mul1 (C := PU9_q1) wf_TU9_7 wf_TU9_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU9_q1 69), sq]
  have p_PU9_q2 : stripMat PU9_q2 = stripMat TU9_7 ^ 4 := by
    rw [← mul1 (C := PU9_q2) wf_PU9_q1 wf_PU9_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU9_q2 69), p_PU9_q1, ← pow_add]
  have p_PU9_a0 : stripMat PU9_a0 = stripMat TU9_7 ^ 6 := by
    rw [← mul1 (C := PU9_a0) wf_PU9_q1 wf_PU9_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU9_a0 69), p_PU9_q1, p_PU9_q2, ← pow_add]
  exact p_PU9_a0

theorem pw_v9 : stripMat PV9_a2 = stripMat TV9_11 ^ 15 := by
  have p_TV9_11 : stripMat TV9_11 = stripMat TV9_11 ^ 1 := (pow_one _).symm
  have p_PV9_q1 : stripMat PV9_q1 = stripMat TV9_11 ^ 2 := by
    rw [← mul1 (C := PV9_q1) wf_TV9_11 wf_TV9_11 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_q1 69), sq]
  have p_PV9_q2 : stripMat PV9_q2 = stripMat TV9_11 ^ 4 := by
    rw [← mul1 (C := PV9_q2) wf_PV9_q1 wf_PV9_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_q2 69), p_PV9_q1, ← pow_add]
  have p_PV9_q3 : stripMat PV9_q3 = stripMat TV9_11 ^ 8 := by
    rw [← mul1 (C := PV9_q3) wf_PV9_q2 wf_PV9_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_q3 69), p_PV9_q2, ← pow_add]
  have p_PV9_a0 : stripMat PV9_a0 = stripMat TV9_11 ^ 3 := by
    rw [← mul1 (C := PV9_a0) wf_TV9_11 wf_PV9_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_a0 69), p_PV9_q1, ← pow_succ']
  have p_PV9_a1 : stripMat PV9_a1 = stripMat TV9_11 ^ 7 := by
    rw [← mul1 (C := PV9_a1) wf_PV9_a0 wf_PV9_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_a1 69), p_PV9_a0, p_PV9_q2, ← pow_add]
  have p_PV9_a2 : stripMat PV9_a2 = stripMat TV9_11 ^ 15 := by
    rw [← mul1 (C := PV9_a2) wf_PV9_a1 wf_PV9_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV9_a2 69), p_PV9_a1, p_PV9_q3, ← pow_add]
  exact p_PV9_a2

theorem tq_9 : bMat (treeQ' gC gD (gTU9, 6, gTV9, 15)) = stripMat QG9 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u9, wp_v9, ← pw_u9, ← pw_v9]
  exact mul1 (C := QG9) wf_PU9_a0 wf_PV9_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG9 69) 

theorem tq_eq_9 : stripMat QG9 = stripMat Q_2e :=
  cancel_A1 (by rw [mul1 (C := QGA9) wf_QG9 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA9 69)]; exact (mul1 (C := QGA9) wf_Q_2e CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA9 69)).symm)

theorem reg_q_9 : regS 647 = treeQ' gC gD (gTU9, 6, gTV9, 15) := by
  apply bMat_injective
  rw [tq_9, tq_eq_9]
  exact vR_Q_2e

end CFSG.LeanEval.Ore.P3AG
