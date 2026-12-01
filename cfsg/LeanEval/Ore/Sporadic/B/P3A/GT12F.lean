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
public import LeanEval.Ore.Sporadic.B.P3A.GT12C0
public import LeanEval.Ore.Sporadic.B.P3A.GT12C1
public import LeanEval.Ore.Sporadic.B.P3A.GT12W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u12 : bMat (wordProd (img2 gC gD) gTU12) = stripMat TU12_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU12 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU12_2 | 3 => stripMat TU12_3 | 4 => stripMat TU12_4 | 5 => stripMat TU12_5 | 6 => stripMat TU12_6 | 7 => stripMat TU12_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU12).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_2 69)).symm
  · exact (mul1 wf_TU12_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_3 69)).symm
  · exact (mul1 wf_TU12_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_4 69)).symm
  · exact (mul1 wf_TU12_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_5 69)).symm
  · exact (mul1 wf_TU12_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_6 69)).symm
  · exact (mul1 wf_TU12_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU12_7 69)).symm

theorem wp_v12 : bMat (wordProd (img2 gC gD) gTV12) = stripMat TV12_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV12 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV12_2 | 3 => stripMat TV12_3 | 4 => stripMat TV12_4 | 5 => stripMat TV12_5 | 6 => stripMat TV12_6 | 7 => stripMat TV12_7 | 8 => stripMat TV12_8 | 9 => stripMat TV12_9 | 10 => stripMat TV12_10 | 11 => stripMat TV12_11 | 12 => stripMat TV12_12 | 13 => stripMat TV12_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gTV12).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_2 69)).symm
  · exact (mul1 wf_TV12_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_3 69)).symm
  · exact (mul1 wf_TV12_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_4 69)).symm
  · exact (mul1 wf_TV12_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_5 69)).symm
  · exact (mul1 wf_TV12_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_6 69)).symm
  · exact (mul1 wf_TV12_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_7 69)).symm
  · exact (mul1 wf_TV12_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_8 69)).symm
  · exact (mul1 wf_TV12_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_9 69)).symm
  · exact (mul1 wf_TV12_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_10 69)).symm
  · exact (mul1 wf_TV12_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_11 69)).symm
  · exact (mul1 wf_TV12_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_12 69)).symm
  · exact (mul1 wf_TV12_12 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV12_13 69)).symm

theorem pw_u12 : stripMat PU12_a0 = stripMat TU12_7 ^ 3 := by
  have p_TU12_7 : stripMat TU12_7 = stripMat TU12_7 ^ 1 := (pow_one _).symm
  have p_PU12_q1 : stripMat PU12_q1 = stripMat TU12_7 ^ 2 := by
    rw [← mul1 (C := PU12_q1) wf_TU12_7 wf_TU12_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU12_q1 69), sq]
  have p_PU12_a0 : stripMat PU12_a0 = stripMat TU12_7 ^ 3 := by
    rw [← mul1 (C := PU12_a0) wf_TU12_7 wf_PU12_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU12_a0 69), p_PU12_q1, ← pow_succ']
  exact p_PU12_a0

theorem pw_v12 : stripMat PV12_a1 = stripMat TV12_13 ^ 7 := by
  have p_TV12_13 : stripMat TV12_13 = stripMat TV12_13 ^ 1 := (pow_one _).symm
  have p_PV12_q1 : stripMat PV12_q1 = stripMat TV12_13 ^ 2 := by
    rw [← mul1 (C := PV12_q1) wf_TV12_13 wf_TV12_13 (by bm_strips4 CFSG.KC.BM.P3A.c_PV12_q1 69), sq]
  have p_PV12_q2 : stripMat PV12_q2 = stripMat TV12_13 ^ 4 := by
    rw [← mul1 (C := PV12_q2) wf_PV12_q1 wf_PV12_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV12_q2 69), p_PV12_q1, ← pow_add]
  have p_PV12_a0 : stripMat PV12_a0 = stripMat TV12_13 ^ 3 := by
    rw [← mul1 (C := PV12_a0) wf_TV12_13 wf_PV12_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV12_a0 69), p_PV12_q1, ← pow_succ']
  have p_PV12_a1 : stripMat PV12_a1 = stripMat TV12_13 ^ 7 := by
    rw [← mul1 (C := PV12_a1) wf_PV12_a0 wf_PV12_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV12_a1 69), p_PV12_a0, p_PV12_q2, ← pow_add]
  exact p_PV12_a1

theorem tq_12 : bMat (treeQ' gC gD (gTU12, 3, gTV12, 7)) = stripMat QG12 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u12, wp_v12, ← pw_u12, ← pw_v12]
  exact mul1 (C := QG12) wf_PU12_a0 wf_PV12_a1 (by bm_strips4 CFSG.KC.BM.P3A.c_QG12 69) 

theorem tq_eq_12 : stripMat QG12 = stripMat Q_8h :=
  cancel_A1 (by rw [mul1 (C := QGA12) wf_QG12 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA12 69)]; exact (mul1 (C := QGA12) wf_Q_8h CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA12 69)).symm)

theorem reg_q_12 : regS 805 = treeQ' gC gD (gTU12, 3, gTV12, 7) := by
  apply bMat_injective
  rw [tq_12, tq_eq_12]
  exact vR_Q_8h

end CFSG.LeanEval.Ore.P3AG
