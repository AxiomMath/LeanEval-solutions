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
public import LeanEval.Ore.Sporadic.B.P3A.GT13C0
public import LeanEval.Ore.Sporadic.B.P3A.GT13C1
public import LeanEval.Ore.Sporadic.B.P3A.GT13W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u13 : bMat (wordProd (img2 gC gD) gTU13) = stripMat TU13_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU13 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU13_2 | 3 => stripMat TU13_3 | 4 => stripMat TU13_4 | 5 => stripMat TU13_5 | 6 => stripMat TU13_6 | 7 => stripMat TU13_7 | 8 => stripMat TU13_8 | 9 => stripMat TU13_9 | 10 => stripMat TU13_10 | 11 => stripMat TU13_11 | 12 => stripMat TU13_12 | 13 => stripMat TU13_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gTU13).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_2 69)).symm
  · exact (mul1 wf_TU13_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_3 69)).symm
  · exact (mul1 wf_TU13_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_4 69)).symm
  · exact (mul1 wf_TU13_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_5 69)).symm
  · exact (mul1 wf_TU13_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_6 69)).symm
  · exact (mul1 wf_TU13_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_7 69)).symm
  · exact (mul1 wf_TU13_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_8 69)).symm
  · exact (mul1 wf_TU13_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_9 69)).symm
  · exact (mul1 wf_TU13_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_10 69)).symm
  · exact (mul1 wf_TU13_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_11 69)).symm
  · exact (mul1 wf_TU13_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_12 69)).symm
  · exact (mul1 wf_TU13_12 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU13_13 69)).symm

theorem wp_v13 : bMat (wordProd (img2 gC gD) gTV13) = stripMat TV13_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV13 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV13_2 | 3 => stripMat TV13_3 | 4 => stripMat TV13_4 | 5 => stripMat TV13_5 | 6 => stripMat TV13_6 | 7 => stripMat TV13_7 | 8 => stripMat TV13_8 | 9 => stripMat TV13_9 | 10 => stripMat TV13_10 | 11 => stripMat TV13_11 | 12 => stripMat TV13_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV13).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_2 69)).symm
  · exact (mul1 wf_TV13_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_3 69)).symm
  · exact (mul1 wf_TV13_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_4 69)).symm
  · exact (mul1 wf_TV13_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_5 69)).symm
  · exact (mul1 wf_TV13_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_6 69)).symm
  · exact (mul1 wf_TV13_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_7 69)).symm
  · exact (mul1 wf_TV13_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_8 69)).symm
  · exact (mul1 wf_TV13_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_9 69)).symm
  · exact (mul1 wf_TV13_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_10 69)).symm
  · exact (mul1 wf_TV13_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_11 69)).symm
  · exact (mul1 wf_TV13_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV13_12 69)).symm

theorem pw_u13 : stripMat PU13_q2 = stripMat TU13_13 ^ 4 := by
  have p_TU13_13 : stripMat TU13_13 = stripMat TU13_13 ^ 1 := (pow_one _).symm
  have p_PU13_q1 : stripMat PU13_q1 = stripMat TU13_13 ^ 2 := by
    rw [← mul1 (C := PU13_q1) wf_TU13_13 wf_TU13_13 (by bm_strips4 CFSG.KC.BM.P3A.c_PU13_q1 69), sq]
  have p_PU13_q2 : stripMat PU13_q2 = stripMat TU13_13 ^ 4 := by
    rw [← mul1 (C := PU13_q2) wf_PU13_q1 wf_PU13_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU13_q2 69), p_PU13_q1, ← pow_add]
  exact p_PU13_q2

theorem pw_v13 : stripMat PV13_a0 = stripMat TV13_12 ^ 3 := by
  have p_TV13_12 : stripMat TV13_12 = stripMat TV13_12 ^ 1 := (pow_one _).symm
  have p_PV13_q1 : stripMat PV13_q1 = stripMat TV13_12 ^ 2 := by
    rw [← mul1 (C := PV13_q1) wf_TV13_12 wf_TV13_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PV13_q1 69), sq]
  have p_PV13_a0 : stripMat PV13_a0 = stripMat TV13_12 ^ 3 := by
    rw [← mul1 (C := PV13_a0) wf_TV13_12 wf_PV13_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV13_a0 69), p_PV13_q1, ← pow_succ']
  exact p_PV13_a0

theorem tq_13 : bMat (treeQ' gC gD (gTU13, 4, gTV13, 3)) = stripMat QG13 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u13, wp_v13, ← pw_u13, ← pw_v13]
  exact mul1 (C := QG13) wf_PU13_q2 wf_PV13_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG13 69) 

theorem tq_eq_13 : stripMat QG13 = stripMat Q_10c :=
  cancel_A1 (by rw [mul1 (C := QGA13) wf_QG13 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA13 69)]; exact (mul1 (C := QGA13) wf_Q_10c CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA13 69)).symm)

theorem reg_q_13 : regS 858 = treeQ' gC gD (gTU13, 4, gTV13, 3) := by
  apply bMat_injective
  rw [tq_13, tq_eq_13]
  exact vR_Q_10c

end CFSG.LeanEval.Ore.P3AG
