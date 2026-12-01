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
public import LeanEval.Ore.Sporadic.B.P3A.GT14C0
public import LeanEval.Ore.Sporadic.B.P3A.GT14C1
public import LeanEval.Ore.Sporadic.B.P3A.GT14W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u14 : bMat (wordProd (img2 gC gD) gTU14) = stripMat TU14_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU14 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU14_2 | 3 => stripMat TU14_3 | 4 => stripMat TU14_4 | 5 => stripMat TU14_5 | 6 => stripMat TU14_6 | 7 => stripMat TU14_7 | 8 => stripMat TU14_8 | 9 => stripMat TU14_9 | 10 => stripMat TU14_10 | 11 => stripMat TU14_11 | 12 => stripMat TU14_12 | 13 => stripMat TU14_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gTU14).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_2 69)).symm
  · exact (mul1 wf_TU14_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_3 69)).symm
  · exact (mul1 wf_TU14_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_4 69)).symm
  · exact (mul1 wf_TU14_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_5 69)).symm
  · exact (mul1 wf_TU14_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_6 69)).symm
  · exact (mul1 wf_TU14_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_7 69)).symm
  · exact (mul1 wf_TU14_7 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_8 69)).symm
  · exact (mul1 wf_TU14_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_9 69)).symm
  · exact (mul1 wf_TU14_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_10 69)).symm
  · exact (mul1 wf_TU14_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_11 69)).symm
  · exact (mul1 wf_TU14_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_12 69)).symm
  · exact (mul1 wf_TU14_12 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU14_13 69)).symm

theorem wp_v14 : bMat (wordProd (img2 gC gD) gTV14) = stripMat TV14_6 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV14 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TV14_2 | 3 => stripMat TV14_3 | 4 => stripMat TV14_4 | 5 => stripMat TV14_5 | 6 => stripMat TV14_6 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 6 := by
    have : (gTV14).length = 6 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV14_2 69)).symm
  · exact (mul1 wf_TV14_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV14_3 69)).symm
  · exact (mul1 wf_TV14_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV14_4 69)).symm
  · exact (mul1 wf_TV14_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV14_5 69)).symm
  · exact (mul1 wf_TV14_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV14_6 69)).symm

theorem pw_u14 : stripMat PU14_q2 = stripMat TU14_13 ^ 4 := by
  have p_TU14_13 : stripMat TU14_13 = stripMat TU14_13 ^ 1 := (pow_one _).symm
  have p_PU14_q1 : stripMat PU14_q1 = stripMat TU14_13 ^ 2 := by
    rw [← mul1 (C := PU14_q1) wf_TU14_13 wf_TU14_13 (by bm_strips4 CFSG.KC.BM.P3A.c_PU14_q1 69), sq]
  have p_PU14_q2 : stripMat PU14_q2 = stripMat TU14_13 ^ 4 := by
    rw [← mul1 (C := PU14_q2) wf_PU14_q1 wf_PU14_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU14_q2 69), p_PU14_q1, ← pow_add]
  exact p_PU14_q2

theorem pw_v14 : stripMat PV14_a2 = stripMat TV14_6 ^ 15 := by
  have p_TV14_6 : stripMat TV14_6 = stripMat TV14_6 ^ 1 := (pow_one _).symm
  have p_PV14_q1 : stripMat PV14_q1 = stripMat TV14_6 ^ 2 := by
    rw [← mul1 (C := PV14_q1) wf_TV14_6 wf_TV14_6 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_q1 69), sq]
  have p_PV14_q2 : stripMat PV14_q2 = stripMat TV14_6 ^ 4 := by
    rw [← mul1 (C := PV14_q2) wf_PV14_q1 wf_PV14_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_q2 69), p_PV14_q1, ← pow_add]
  have p_PV14_q3 : stripMat PV14_q3 = stripMat TV14_6 ^ 8 := by
    rw [← mul1 (C := PV14_q3) wf_PV14_q2 wf_PV14_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_q3 69), p_PV14_q2, ← pow_add]
  have p_PV14_a0 : stripMat PV14_a0 = stripMat TV14_6 ^ 3 := by
    rw [← mul1 (C := PV14_a0) wf_TV14_6 wf_PV14_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_a0 69), p_PV14_q1, ← pow_succ']
  have p_PV14_a1 : stripMat PV14_a1 = stripMat TV14_6 ^ 7 := by
    rw [← mul1 (C := PV14_a1) wf_PV14_a0 wf_PV14_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_a1 69), p_PV14_a0, p_PV14_q2, ← pow_add]
  have p_PV14_a2 : stripMat PV14_a2 = stripMat TV14_6 ^ 15 := by
    rw [← mul1 (C := PV14_a2) wf_PV14_a1 wf_PV14_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV14_a2 69), p_PV14_a1, p_PV14_q3, ← pow_add]
  exact p_PV14_a2

theorem tq_14 : bMat (treeQ' gC gD (gTU14, 4, gTV14, 15)) = stripMat QG14 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u14, wp_v14, ← pw_u14, ← pw_v14]
  exact mul1 (C := QG14) wf_PU14_q2 wf_PV14_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG14 69) 

theorem tq_eq_14 : stripMat QG14 = stripMat Q_10d :=
  cancel_A1 (by rw [mul1 (C := QGA14) wf_QG14 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA14 69)]; exact (mul1 (C := QGA14) wf_Q_10d CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA14 69)).symm)

theorem reg_q_14 : regS 903 = treeQ' gC gD (gTU14, 4, gTV14, 15) := by
  apply bMat_injective
  rw [tq_14, tq_eq_14]
  exact vR_Q_10d

end CFSG.LeanEval.Ore.P3AG
