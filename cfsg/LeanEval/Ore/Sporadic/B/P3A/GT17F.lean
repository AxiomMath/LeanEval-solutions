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
public import LeanEval.Ore.Sporadic.B.P3A.GT17C0
public import LeanEval.Ore.Sporadic.B.P3A.GT17C1
public import LeanEval.Ore.Sporadic.B.P3A.GT17W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u17 : bMat (wordProd (img2 gC gD) gTU17) = stripMat TU17_10 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU17 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU17_2 | 3 => stripMat TU17_3 | 4 => stripMat TU17_4 | 5 => stripMat TU17_5 | 6 => stripMat TU17_6 | 7 => stripMat TU17_7 | 8 => stripMat TU17_8 | 9 => stripMat TU17_9 | 10 => stripMat TU17_10 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 10 := by
    have : (gTU17).length = 10 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_2 69)).symm
  · exact (mul1 wf_TU17_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_3 69)).symm
  · exact (mul1 wf_TU17_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_4 69)).symm
  · exact (mul1 wf_TU17_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_5 69)).symm
  · exact (mul1 wf_TU17_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_6 69)).symm
  · exact (mul1 wf_TU17_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_7 69)).symm
  · exact (mul1 wf_TU17_7 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_8 69)).symm
  · exact (mul1 wf_TU17_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_9 69)).symm
  · exact (mul1 wf_TU17_9 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU17_10 69)).symm

theorem wp_v17 : bMat (wordProd (img2 gC gD) gTV17) = stripMat TV17_6 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV17 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV17_2 | 3 => stripMat TV17_3 | 4 => stripMat TV17_4 | 5 => stripMat TV17_5 | 6 => stripMat TV17_6 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 6 := by
    have : (gTV17).length = 6 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV17_2 69)).symm
  · exact (mul1 wf_TV17_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV17_3 69)).symm
  · exact (mul1 wf_TV17_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV17_4 69)).symm
  · exact (mul1 wf_TV17_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV17_5 69)).symm
  · exact (mul1 wf_TV17_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV17_6 69)).symm

theorem pw_u17 : stripMat PU17_a0 = stripMat TU17_10 ^ 6 := by
  have p_TU17_10 : stripMat TU17_10 = stripMat TU17_10 ^ 1 := (pow_one _).symm
  have p_PU17_q1 : stripMat PU17_q1 = stripMat TU17_10 ^ 2 := by
    rw [← mul1 (C := PU17_q1) wf_TU17_10 wf_TU17_10 (by bm_strips4 CFSG.KC.BM.P3A.c_PU17_q1 69), sq]
  have p_PU17_q2 : stripMat PU17_q2 = stripMat TU17_10 ^ 4 := by
    rw [← mul1 (C := PU17_q2) wf_PU17_q1 wf_PU17_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU17_q2 69), p_PU17_q1, ← pow_add]
  have p_PU17_a0 : stripMat PU17_a0 = stripMat TU17_10 ^ 6 := by
    rw [← mul1 (C := PU17_a0) wf_PU17_q1 wf_PU17_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PU17_a0 69), p_PU17_q1, p_PU17_q2, ← pow_add]
  exact p_PU17_a0

theorem pw_v17 : stripMat PV17_a2 = stripMat TV17_6 ^ 15 := by
  have p_TV17_6 : stripMat TV17_6 = stripMat TV17_6 ^ 1 := (pow_one _).symm
  have p_PV17_q1 : stripMat PV17_q1 = stripMat TV17_6 ^ 2 := by
    rw [← mul1 (C := PV17_q1) wf_TV17_6 wf_TV17_6 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_q1 69), sq]
  have p_PV17_q2 : stripMat PV17_q2 = stripMat TV17_6 ^ 4 := by
    rw [← mul1 (C := PV17_q2) wf_PV17_q1 wf_PV17_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_q2 69), p_PV17_q1, ← pow_add]
  have p_PV17_q3 : stripMat PV17_q3 = stripMat TV17_6 ^ 8 := by
    rw [← mul1 (C := PV17_q3) wf_PV17_q2 wf_PV17_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_q3 69), p_PV17_q2, ← pow_add]
  have p_PV17_a0 : stripMat PV17_a0 = stripMat TV17_6 ^ 3 := by
    rw [← mul1 (C := PV17_a0) wf_TV17_6 wf_PV17_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_a0 69), p_PV17_q1, ← pow_succ']
  have p_PV17_a1 : stripMat PV17_a1 = stripMat TV17_6 ^ 7 := by
    rw [← mul1 (C := PV17_a1) wf_PV17_a0 wf_PV17_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_a1 69), p_PV17_a0, p_PV17_q2, ← pow_add]
  have p_PV17_a2 : stripMat PV17_a2 = stripMat TV17_6 ^ 15 := by
    rw [← mul1 (C := PV17_a2) wf_PV17_a1 wf_PV17_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV17_a2 69), p_PV17_a1, p_PV17_q3, ← pow_add]
  exact p_PV17_a2

theorem tq_17 : bMat (treeQ' gC gD (gTU17, 6, gTV17, 15)) = stripMat QG17 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u17, wp_v17, ← pw_u17, ← pw_v17]
  exact mul1 (C := QG17) wf_PU17_a0 wf_PV17_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG17 69) 

theorem tq_eq_17 : stripMat QG17 = stripMat Q_14c :=
  cancel_A1 (by rw [mul1 (C := QGA17) wf_QG17 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA17 69)]; exact (mul1 (C := QGA17) wf_Q_14c CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA17 69)).symm)

theorem reg_q_17 : regS 1060 = treeQ' gC gD (gTU17, 6, gTV17, 15) := by
  apply bMat_injective
  rw [tq_17, tq_eq_17]
  exact vR_Q_14c

end CFSG.LeanEval.Ore.P3AG
