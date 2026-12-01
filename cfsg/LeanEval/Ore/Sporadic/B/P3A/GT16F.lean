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
public import LeanEval.Ore.Sporadic.B.P3A.GT16C0
public import LeanEval.Ore.Sporadic.B.P3A.GT16C1
public import LeanEval.Ore.Sporadic.B.P3A.GT16W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u16 : bMat (wordProd (img2 gC gD) gTU16) = stripMat TU16_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU16 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU16_2 | 3 => stripMat TU16_3 | 4 => stripMat TU16_4 | 5 => stripMat TU16_5 | 6 => stripMat TU16_6 | 7 => stripMat TU16_7 | 8 => stripMat TU16_8 | 9 => stripMat TU16_9 | 10 => stripMat TU16_10 | 11 => stripMat TU16_11 | 12 => stripMat TU16_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTU16).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_2 69)).symm
  · exact (mul1 wf_TU16_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_3 69)).symm
  · exact (mul1 wf_TU16_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_4 69)).symm
  · exact (mul1 wf_TU16_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_5 69)).symm
  · exact (mul1 wf_TU16_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_6 69)).symm
  · exact (mul1 wf_TU16_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_7 69)).symm
  · exact (mul1 wf_TU16_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_8 69)).symm
  · exact (mul1 wf_TU16_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_9 69)).symm
  · exact (mul1 wf_TU16_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_10 69)).symm
  · exact (mul1 wf_TU16_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_11 69)).symm
  · exact (mul1 wf_TU16_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU16_12 69)).symm

theorem wp_v16 : bMat (wordProd (img2 gC gD) gTV16) = stripMat TV16_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV16 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV16_2 | 3 => stripMat TV16_3 | 4 => stripMat TV16_4 | 5 => stripMat TV16_5 | 6 => stripMat TV16_6 | 7 => stripMat TV16_7 | 8 => stripMat TV16_8 | 9 => stripMat TV16_9 | 10 => stripMat TV16_10 | 11 => stripMat TV16_11 | 12 => stripMat TV16_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV16).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_2 69)).symm
  · exact (mul1 wf_TV16_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_3 69)).symm
  · exact (mul1 wf_TV16_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_4 69)).symm
  · exact (mul1 wf_TV16_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_5 69)).symm
  · exact (mul1 wf_TV16_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_6 69)).symm
  · exact (mul1 wf_TV16_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_7 69)).symm
  · exact (mul1 wf_TV16_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_8 69)).symm
  · exact (mul1 wf_TV16_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_9 69)).symm
  · exact (mul1 wf_TV16_9 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_10 69)).symm
  · exact (mul1 wf_TV16_10 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_11 69)).symm
  · exact (mul1 wf_TV16_11 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV16_12 69)).symm

theorem pw_u16 : stripMat PU16_a0 = stripMat TU16_12 ^ 3 := by
  have p_TU16_12 : stripMat TU16_12 = stripMat TU16_12 ^ 1 := (pow_one _).symm
  have p_PU16_q1 : stripMat PU16_q1 = stripMat TU16_12 ^ 2 := by
    rw [← mul1 (C := PU16_q1) wf_TU16_12 wf_TU16_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PU16_q1 69), sq]
  have p_PU16_a0 : stripMat PU16_a0 = stripMat TU16_12 ^ 3 := by
    rw [← mul1 (C := PU16_a0) wf_TU16_12 wf_PU16_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU16_a0 69), p_PU16_q1, ← pow_succ']
  exact p_PU16_a0

theorem pw_v16 : stripMat PV16_a1 = stripMat TV16_12 ^ 7 := by
  have p_TV16_12 : stripMat TV16_12 = stripMat TV16_12 ^ 1 := (pow_one _).symm
  have p_PV16_q1 : stripMat PV16_q1 = stripMat TV16_12 ^ 2 := by
    rw [← mul1 (C := PV16_q1) wf_TV16_12 wf_TV16_12 (by bm_strips4 CFSG.KC.BM.P3A.c_PV16_q1 69), sq]
  have p_PV16_q2 : stripMat PV16_q2 = stripMat TV16_12 ^ 4 := by
    rw [← mul1 (C := PV16_q2) wf_PV16_q1 wf_PV16_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV16_q2 69), p_PV16_q1, ← pow_add]
  have p_PV16_a0 : stripMat PV16_a0 = stripMat TV16_12 ^ 3 := by
    rw [← mul1 (C := PV16_a0) wf_TV16_12 wf_PV16_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV16_a0 69), p_PV16_q1, ← pow_succ']
  have p_PV16_a1 : stripMat PV16_a1 = stripMat TV16_12 ^ 7 := by
    rw [← mul1 (C := PV16_a1) wf_PV16_a0 wf_PV16_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV16_a1 69), p_PV16_a0, p_PV16_q2, ← pow_add]
  exact p_PV16_a1

theorem tq_16 : bMat (treeQ' gC gD (gTU16, 3, gTV16, 7)) = stripMat QG16 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u16, wp_v16, ← pw_u16, ← pw_v16]
  exact mul1 (C := QG16) wf_PU16_a0 wf_PV16_a1 (by bm_strips4 CFSG.KC.BM.P3A.c_QG16 69) 

theorem tq_eq_16 : stripMat QG16 = stripMat Q_14b :=
  cancel_A1 (by rw [mul1 (C := QGA16) wf_QG16 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA16 69)]; exact (mul1 (C := QGA16) wf_Q_14b CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA16 69)).symm)

theorem reg_q_16 : regS 1014 = treeQ' gC gD (gTU16, 3, gTV16, 7) := by
  apply bMat_injective
  rw [tq_16, tq_eq_16]
  exact vR_Q_14b

end CFSG.LeanEval.Ore.P3AG
