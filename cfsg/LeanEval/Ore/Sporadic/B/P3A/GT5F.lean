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
public import LeanEval.Ore.Sporadic.B.P3A.GT5C0
public import LeanEval.Ore.Sporadic.B.P3A.GT5C1
public import LeanEval.Ore.Sporadic.B.P3A.GT5W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u5 : bMat (wordProd (img2 gC gD) gTU5) = stripMat TU5_9 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU5 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TU5_2 | 3 => stripMat TU5_3 | 4 => stripMat TU5_4 | 5 => stripMat TU5_5 | 6 => stripMat TU5_6 | 7 => stripMat TU5_7 | 8 => stripMat TU5_8 | 9 => stripMat TU5_9 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 9 := by
    have : (gTU5).length = 9 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_2 69)).symm
  · exact (mul1 wf_TU5_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_3 69)).symm
  · exact (mul1 wf_TU5_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_4 69)).symm
  · exact (mul1 wf_TU5_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_5 69)).symm
  · exact (mul1 wf_TU5_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_6 69)).symm
  · exact (mul1 wf_TU5_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_7 69)).symm
  · exact (mul1 wf_TU5_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_8 69)).symm
  · exact (mul1 wf_TU5_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU5_9 69)).symm

theorem wp_v5 : bMat (wordProd (img2 gC gD) gTV5) = stripMat TV5_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV5 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TV5_2 | 3 => stripMat TV5_3 | 4 => stripMat TV5_4 | 5 => stripMat TV5_5 | 6 => stripMat TV5_6 | 7 => stripMat TV5_7 | 8 => stripMat TV5_8 | 9 => stripMat TV5_9 | 10 => stripMat TV5_10 | 11 => stripMat TV5_11 | 12 => stripMat TV5_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV5).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_2 69)).symm
  · exact (mul1 wf_TV5_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_3 69)).symm
  · exact (mul1 wf_TV5_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_4 69)).symm
  · exact (mul1 wf_TV5_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_5 69)).symm
  · exact (mul1 wf_TV5_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_6 69)).symm
  · exact (mul1 wf_TV5_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_7 69)).symm
  · exact (mul1 wf_TV5_7 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_8 69)).symm
  · exact (mul1 wf_TV5_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_9 69)).symm
  · exact (mul1 wf_TV5_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_10 69)).symm
  · exact (mul1 wf_TV5_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_11 69)).symm
  · exact (mul1 wf_TV5_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV5_12 69)).symm

theorem pw_u5 : stripMat PU5_q2 = stripMat TU5_9 ^ 4 := by
  have p_TU5_9 : stripMat TU5_9 = stripMat TU5_9 ^ 1 := (pow_one _).symm
  have p_PU5_q1 : stripMat PU5_q1 = stripMat TU5_9 ^ 2 := by
    rw [← mul1 (C := PU5_q1) wf_TU5_9 wf_TU5_9 (by bm_strips4 CFSG.KC.BM.P3A.c_PU5_q1 69), sq]
  have p_PU5_q2 : stripMat PU5_q2 = stripMat TU5_9 ^ 4 := by
    rw [← mul1 (C := PU5_q2) wf_PU5_q1 wf_PU5_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU5_q2 69), p_PU5_q1, ← pow_add]
  exact p_PU5_q2

theorem pw_v5 : stripMat PV5_a0 = stripMat TV5_12 ^ 3 := by
  have p_TV5_12 : stripMat TV5_12 = stripMat TV5_12 ^ 1 := (pow_one _).symm
  have p_PV5_q1 : stripMat PV5_q1 = stripMat TV5_12 ^ 2 := by
    rw [← mul1 (C := PV5_q1) wf_TV5_12 wf_TV5_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PV5_q1 69), sq]
  have p_PV5_a0 : stripMat PV5_a0 = stripMat TV5_12 ^ 3 := by
    rw [← mul1 (C := PV5_a0) wf_TV5_12 wf_PV5_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV5_a0 69), p_PV5_q1, ← pow_succ']
  exact p_PV5_a0

theorem tq_5 : bMat (treeQ' gC gD (gTU5, 4, gTV5, 3)) = stripMat QG5 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u5, wp_v5, ← pw_u5, ← pw_v5]
  exact mul1 (C := QG5) wf_PU5_q2 wf_PV5_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG5 69) 

theorem tq_eq_5 : stripMat QG5 = stripMat Q_20b :=
  cancel_A1 (by rw [mul1 (C := QGA5) wf_QG5 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA5 69)]; exact (mul1 (C := QGA5) wf_Q_20b CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA5 69)).symm)

theorem reg_q_5 : regS 461 = treeQ' gC gD (gTU5, 4, gTV5, 3) := by
  apply bMat_injective
  rw [tq_5, tq_eq_5]
  exact vR_Q_20b

end CFSG.LeanEval.Ore.P3AG
