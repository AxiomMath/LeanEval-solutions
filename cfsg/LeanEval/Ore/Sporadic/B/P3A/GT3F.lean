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
public import LeanEval.Ore.Sporadic.B.P3A.GT3C0
public import LeanEval.Ore.Sporadic.B.P3A.GT3C1
public import LeanEval.Ore.Sporadic.B.P3A.GT3W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u3 : bMat (wordProd (img2 gC gD) gTU3) = stripMat TU3_12 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU3 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU3_2 | 3 => stripMat TU3_3 | 4 => stripMat TU3_4 | 5 => stripMat TU3_5 | 6 => stripMat TU3_6 | 7 => stripMat TU3_7 | 8 => stripMat TU3_8 | 9 => stripMat TU3_9 | 10 => stripMat TU3_10 | 11 => stripMat TU3_11 | 12 => stripMat TU3_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTU3).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_2 69)).symm
  · exact (mul1 wf_TU3_2 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_3 69)).symm
  · exact (mul1 wf_TU3_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_4 69)).symm
  · exact (mul1 wf_TU3_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_5 69)).symm
  · exact (mul1 wf_TU3_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_6 69)).symm
  · exact (mul1 wf_TU3_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_7 69)).symm
  · exact (mul1 wf_TU3_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_8 69)).symm
  · exact (mul1 wf_TU3_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_9 69)).symm
  · exact (mul1 wf_TU3_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_10 69)).symm
  · exact (mul1 wf_TU3_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_11 69)).symm
  · exact (mul1 wf_TU3_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU3_12 69)).symm

theorem wp_v3 : bMat (wordProd (img2 gC gD) gTV3) = stripMat TV3_14 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV3 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GC | 2 => stripMat TV3_2 | 3 => stripMat TV3_3 | 4 => stripMat TV3_4 | 5 => stripMat TV3_5 | 6 => stripMat TV3_6 | 7 => stripMat TV3_7 | 8 => stripMat TV3_8 | 9 => stripMat TV3_9 | 10 => stripMat TV3_10 | 11 => stripMat TV3_11 | 12 => stripMat TV3_12 | 13 => stripMat TV3_13 | 14 => stripMat TV3_14 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 14 := by
    have : (gTV3).length = 14 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GC wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_2 69)).symm
  · exact (mul1 wf_TV3_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_3 69)).symm
  · exact (mul1 wf_TV3_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_4 69)).symm
  · exact (mul1 wf_TV3_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_5 69)).symm
  · exact (mul1 wf_TV3_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_6 69)).symm
  · exact (mul1 wf_TV3_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_7 69)).symm
  · exact (mul1 wf_TV3_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_8 69)).symm
  · exact (mul1 wf_TV3_8 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_9 69)).symm
  · exact (mul1 wf_TV3_9 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_10 69)).symm
  · exact (mul1 wf_TV3_10 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_11 69)).symm
  · exact (mul1 wf_TV3_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_12 69)).symm
  · exact (mul1 wf_TV3_12 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_13 69)).symm
  · exact (mul1 wf_TV3_13 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV3_14 69)).symm

theorem pw_u3 : stripMat TU3_12 = stripMat TU3_12 ^ 1 := (pow_one _).symm

theorem pw_v3 : stripMat PV3_a0 = stripMat TV3_14 ^ 5 := by
  have p_TV3_14 : stripMat TV3_14 = stripMat TV3_14 ^ 1 := (pow_one _).symm
  have p_PV3_q1 : stripMat PV3_q1 = stripMat TV3_14 ^ 2 := by
    rw [← mul1 (C := PV3_q1) wf_TV3_14 wf_TV3_14 (by bm_strips4 CFSG.KC.BM.P3A.c_PV3_q1 69), sq]
  have p_PV3_q2 : stripMat PV3_q2 = stripMat TV3_14 ^ 4 := by
    rw [← mul1 (C := PV3_q2) wf_PV3_q1 wf_PV3_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV3_q2 69), p_PV3_q1, ← pow_add]
  have p_PV3_a0 : stripMat PV3_a0 = stripMat TV3_14 ^ 5 := by
    rw [← mul1 (C := PV3_a0) wf_TV3_14 wf_PV3_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV3_a0 69), p_PV3_q2, ← pow_succ']
  exact p_PV3_a0

theorem tq_3 : bMat (treeQ' gC gD (gTU3, 1, gTV3, 5)) = stripMat QG3 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u3, wp_v3, ← pw_u3, ← pw_v3]
  exact mul1 (C := QG3) wf_TU3_12 wf_PV3_a0 (by bm_strips4 CFSG.KC.BM.P3A.c_QG3 69) 

theorem tq_eq_3 : stripMat QG3 = stripMat Q_4i :=
  cancel_A1 (by rw [mul1 (C := QGA3) wf_QG3 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA3 69)]; exact (mul1 (C := QGA3) wf_Q_4i CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA3 69)).symm)

theorem reg_q_3 : regS 359 = treeQ' gC gD (gTU3, 1, gTV3, 5) := by
  apply bMat_injective
  rw [tq_3, tq_eq_3]
  exact vR_Q_4i

end CFSG.LeanEval.Ore.P3AG
