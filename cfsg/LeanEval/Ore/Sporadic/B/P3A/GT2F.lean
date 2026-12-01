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
public import LeanEval.Ore.Sporadic.B.P3A.GT2C0
public import LeanEval.Ore.Sporadic.B.P3A.GT2C1
public import LeanEval.Ore.Sporadic.B.P3A.GT2W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u2 : bMat (wordProd (img2 gC gD) gTU2) = stripMat TU2_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU2 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU2_2 | 3 => stripMat TU2_3 | 4 => stripMat TU2_4 | 5 => stripMat TU2_5 | 6 => stripMat TU2_6 | 7 => stripMat TU2_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU2).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_2 69)).symm
  · exact (mul1 wf_TU2_2 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_3 69)).symm
  · exact (mul1 wf_TU2_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_4 69)).symm
  · exact (mul1 wf_TU2_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_5 69)).symm
  · exact (mul1 wf_TU2_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_6 69)).symm
  · exact (mul1 wf_TU2_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU2_7 69)).symm

theorem wp_v2 : bMat (wordProd (img2 gC gD) gTV2) = stripMat TV2_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV2 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TV2_2 | 3 => stripMat TV2_3 | 4 => stripMat TV2_4 | 5 => stripMat TV2_5 | 6 => stripMat TV2_6 | 7 => stripMat TV2_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTV2).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_2 69)).symm
  · exact (mul1 wf_TV2_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_3 69)).symm
  · exact (mul1 wf_TV2_3 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_4 69)).symm
  · exact (mul1 wf_TV2_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_5 69)).symm
  · exact (mul1 wf_TV2_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_6 69)).symm
  · exact (mul1 wf_TV2_6 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV2_7 69)).symm

theorem pw_u2 : stripMat PU2_q1 = stripMat TU2_7 ^ 2 := by
  have p_TU2_7 : stripMat TU2_7 = stripMat TU2_7 ^ 1 := (pow_one _).symm
  have p_PU2_q1 : stripMat PU2_q1 = stripMat TU2_7 ^ 2 := by
    rw [← mul1 (C := PU2_q1) wf_TU2_7 wf_TU2_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU2_q1 69), sq]
  exact p_PU2_q1

theorem pw_v2 : stripMat PV2_a2 = stripMat TV2_7 ^ 15 := by
  have p_TV2_7 : stripMat TV2_7 = stripMat TV2_7 ^ 1 := (pow_one _).symm
  have p_PV2_q1 : stripMat PV2_q1 = stripMat TV2_7 ^ 2 := by
    rw [← mul1 (C := PV2_q1) wf_TV2_7 wf_TV2_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_q1 69), sq]
  have p_PV2_q2 : stripMat PV2_q2 = stripMat TV2_7 ^ 4 := by
    rw [← mul1 (C := PV2_q2) wf_PV2_q1 wf_PV2_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_q2 69), p_PV2_q1, ← pow_add]
  have p_PV2_q3 : stripMat PV2_q3 = stripMat TV2_7 ^ 8 := by
    rw [← mul1 (C := PV2_q3) wf_PV2_q2 wf_PV2_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_q3 69), p_PV2_q2, ← pow_add]
  have p_PV2_a0 : stripMat PV2_a0 = stripMat TV2_7 ^ 3 := by
    rw [← mul1 (C := PV2_a0) wf_TV2_7 wf_PV2_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_a0 69), p_PV2_q1, ← pow_succ']
  have p_PV2_a1 : stripMat PV2_a1 = stripMat TV2_7 ^ 7 := by
    rw [← mul1 (C := PV2_a1) wf_PV2_a0 wf_PV2_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_a1 69), p_PV2_a0, p_PV2_q2, ← pow_add]
  have p_PV2_a2 : stripMat PV2_a2 = stripMat TV2_7 ^ 15 := by
    rw [← mul1 (C := PV2_a2) wf_PV2_a1 wf_PV2_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV2_a2 69), p_PV2_a1, p_PV2_q3, ← pow_add]
  exact p_PV2_a2

theorem tq_2 : bMat (treeQ' gC gD (gTU2, 2, gTV2, 15)) = stripMat QG2 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u2, wp_v2, ← pw_u2, ← pw_v2]
  exact mul1 (C := QG2) wf_PU2_q1 wf_PV2_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG2 69) 

theorem tq_eq_2 : stripMat QG2 = stripMat Q_4h :=
  cancel_A1 (by rw [mul1 (C := QGA2) wf_QG2 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA2 69)]; exact (mul1 (C := QGA2) wf_Q_4h CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA2 69)).symm)

theorem reg_q_2 : regS 308 = treeQ' gC gD (gTU2, 2, gTV2, 15) := by
  apply bMat_injective
  rw [tq_2, tq_eq_2]
  exact vR_Q_4h

end CFSG.LeanEval.Ore.P3AG
