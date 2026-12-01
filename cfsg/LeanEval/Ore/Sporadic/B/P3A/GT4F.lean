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
public import LeanEval.Ore.Sporadic.B.P3A.GT4C0
public import LeanEval.Ore.Sporadic.B.P3A.GT4C1
public import LeanEval.Ore.Sporadic.B.P3A.GT4W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u4 : bMat (wordProd (img2 gC gD) gTU4) = stripMat TU4_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU4 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU4_2 | 3 => stripMat TU4_3 | 4 => stripMat TU4_4 | 5 => stripMat TU4_5 | 6 => stripMat TU4_6 | 7 => stripMat TU4_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU4).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_2 69)).symm
  · exact (mul1 wf_TU4_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_3 69)).symm
  · exact (mul1 wf_TU4_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_4 69)).symm
  · exact (mul1 wf_TU4_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_5 69)).symm
  · exact (mul1 wf_TU4_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_6 69)).symm
  · exact (mul1 wf_TU4_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU4_7 69)).symm

theorem wp_v4 : bMat (wordProd (img2 gC gD) gTV4) = stripMat TV4_14 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV4 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TV4_2 | 3 => stripMat TV4_3 | 4 => stripMat TV4_4 | 5 => stripMat TV4_5 | 6 => stripMat TV4_6 | 7 => stripMat TV4_7 | 8 => stripMat TV4_8 | 9 => stripMat TV4_9 | 10 => stripMat TV4_10 | 11 => stripMat TV4_11 | 12 => stripMat TV4_12 | 13 => stripMat TV4_13 | 14 => stripMat TV4_14 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 14 := by
    have : (gTV4).length = 14 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_2 69)).symm
  · exact (mul1 wf_TV4_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_3 69)).symm
  · exact (mul1 wf_TV4_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_4 69)).symm
  · exact (mul1 wf_TV4_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_5 69)).symm
  · exact (mul1 wf_TV4_5 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_6 69)).symm
  · exact (mul1 wf_TV4_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_7 69)).symm
  · exact (mul1 wf_TV4_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_8 69)).symm
  · exact (mul1 wf_TV4_8 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_9 69)).symm
  · exact (mul1 wf_TV4_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_10 69)).symm
  · exact (mul1 wf_TV4_10 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_11 69)).symm
  · exact (mul1 wf_TV4_11 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_12 69)).symm
  · exact (mul1 wf_TV4_12 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_13 69)).symm
  · exact (mul1 wf_TV4_13 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV4_14 69)).symm

theorem pw_u4 : stripMat PU4_a0 = stripMat TU4_7 ^ 6 := by
  have p_TU4_7 : stripMat TU4_7 = stripMat TU4_7 ^ 1 := (pow_one _).symm
  have p_PU4_q1 : stripMat PU4_q1 = stripMat TU4_7 ^ 2 := by
    rw [← mul1 (C := PU4_q1) wf_TU4_7 wf_TU4_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU4_q1 69), sq]
  have p_PU4_q2 : stripMat PU4_q2 = stripMat TU4_7 ^ 4 := by
    rw [← mul1 (C := PU4_q2) wf_PU4_q1 wf_PU4_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU4_q2 69), p_PU4_q1, ← pow_add]
  have p_PU4_a0 : stripMat PU4_a0 = stripMat TU4_7 ^ 6 := by
    rw [← mul1 (C := PU4_a0) wf_PU4_q1 wf_PU4_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU4_a0 69), p_PU4_q1, p_PU4_q2, ← pow_add]
  exact p_PU4_a0

theorem pw_v4 : stripMat PV4_a1 = stripMat TV4_14 ^ 7 := by
  have p_TV4_14 : stripMat TV4_14 = stripMat TV4_14 ^ 1 := (pow_one _).symm
  have p_PV4_q1 : stripMat PV4_q1 = stripMat TV4_14 ^ 2 := by
    rw [← mul1 (C := PV4_q1) wf_TV4_14 wf_TV4_14 (by bm_strips4 CFSG.KC.BM.P3A.c_PV4_q1 69), sq]
  have p_PV4_q2 : stripMat PV4_q2 = stripMat TV4_14 ^ 4 := by
    rw [← mul1 (C := PV4_q2) wf_PV4_q1 wf_PV4_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV4_q2 69), p_PV4_q1, ← pow_add]
  have p_PV4_a0 : stripMat PV4_a0 = stripMat TV4_14 ^ 3 := by
    rw [← mul1 (C := PV4_a0) wf_TV4_14 wf_PV4_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV4_a0 69), p_PV4_q1, ← pow_succ']
  have p_PV4_a1 : stripMat PV4_a1 = stripMat TV4_14 ^ 7 := by
    rw [← mul1 (C := PV4_a1) wf_PV4_a0 wf_PV4_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV4_a1 69), p_PV4_a0, p_PV4_q2, ← pow_add]
  exact p_PV4_a1

theorem tq_4 : bMat (treeQ' gC gD (gTU4, 6, gTV4, 7)) = stripMat QG4 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u4, wp_v4, ← pw_u4, ← pw_v4]
  exact mul1 (C := QG4) wf_PU4_a0 wf_PV4_a1 (by bm_strips4 CFSG.KC.BM.P3A.c_QG4 69) 

theorem tq_eq_4 : stripMat QG4 = stripMat Q_8g :=
  cancel_A1 (by rw [mul1 (C := QGA4) wf_QG4 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA4 69)]; exact (mul1 (C := QGA4) wf_Q_8g CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA4 69)).symm)

theorem reg_q_4 : regS 406 = treeQ' gC gD (gTU4, 6, gTV4, 7) := by
  apply bMat_injective
  rw [tq_4, tq_eq_4]
  exact vR_Q_8g

end CFSG.LeanEval.Ore.P3AG
