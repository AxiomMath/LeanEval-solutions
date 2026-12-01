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
public import LeanEval.Ore.Sporadic.B.P3A.GT8C0
public import LeanEval.Ore.Sporadic.B.P3A.GT8C1
public import LeanEval.Ore.Sporadic.B.P3A.GT8W

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_u8 : bMat (wordProd (img2 gC gD) gTU8) = stripMat TU8_7 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTU8 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat GD | 2 => stripMat TU8_2 | 3 => stripMat TU8_3 | 4 => stripMat TU8_4 | 5 => stripMat TU8_5 | 6 => stripMat TU8_6 | 7 => stripMat TU8_7 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 7 := by
    have : (gTU8).length = 7 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_GD wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_2 69)).symm
  · exact (mul1 wf_TU8_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_3 69)).symm
  · exact (mul1 wf_TU8_3 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_4 69)).symm
  · exact (mul1 wf_TU8_4 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_5 69)).symm
  · exact (mul1 wf_TU8_5 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_6 69)).symm
  · exact (mul1 wf_TU8_6 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TU8_7 69)).symm

theorem wp_v8 : bMat (wordProd (img2 gC gD) gTV8) = stripMat TV8_6 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gTV8 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TV8_2 | 3 => stripMat TV8_3 | 4 => stripMat TV8_4 | 5 => stripMat TV8_5 | 6 => stripMat TV8_6 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 6 := by
    have : (gTV8).length = 6 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV8_2 69)).symm
  · exact (mul1 wf_TV8_2 wf_GD (by bm_strips4 CFSG.KC.BM.P3A.c_TV8_3 69)).symm
  · exact (mul1 wf_TV8_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV8_4 69)).symm
  · exact (mul1 wf_TV8_4 wf_GC (by bm_strips4 CFSG.KC.BM.P3A.c_TV8_5 69)).symm
  · exact (mul1 wf_TV8_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3A.c_TV8_6 69)).symm

theorem pw_u8 : stripMat PU8_a0 = stripMat TU8_7 ^ 3 := by
  have p_TU8_7 : stripMat TU8_7 = stripMat TU8_7 ^ 1 := (pow_one _).symm
  have p_PU8_q1 : stripMat PU8_q1 = stripMat TU8_7 ^ 2 := by
    rw [← mul1 (C := PU8_q1) wf_TU8_7 wf_TU8_7 (by bm_strips4 CFSG.KC.BM.P3A.c_PU8_q1 69), sq]
  have p_PU8_a0 : stripMat PU8_a0 = stripMat TU8_7 ^ 3 := by
    rw [← mul1 (C := PU8_a0) wf_TU8_7 wf_PU8_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PU8_a0 69), p_PU8_q1, ← pow_succ']
  exact p_PU8_a0

theorem pw_v8 : stripMat PV8_a2 = stripMat TV8_6 ^ 15 := by
  have p_TV8_6 : stripMat TV8_6 = stripMat TV8_6 ^ 1 := (pow_one _).symm
  have p_PV8_q1 : stripMat PV8_q1 = stripMat TV8_6 ^ 2 := by
    rw [← mul1 (C := PV8_q1) wf_TV8_6 wf_TV8_6 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_q1 69), sq]
  have p_PV8_q2 : stripMat PV8_q2 = stripMat TV8_6 ^ 4 := by
    rw [← mul1 (C := PV8_q2) wf_PV8_q1 wf_PV8_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_q2 69), p_PV8_q1, ← pow_add]
  have p_PV8_q3 : stripMat PV8_q3 = stripMat TV8_6 ^ 8 := by
    rw [← mul1 (C := PV8_q3) wf_PV8_q2 wf_PV8_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_q3 69), p_PV8_q2, ← pow_add]
  have p_PV8_a0 : stripMat PV8_a0 = stripMat TV8_6 ^ 3 := by
    rw [← mul1 (C := PV8_a0) wf_TV8_6 wf_PV8_q1 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_a0 69), p_PV8_q1, ← pow_succ']
  have p_PV8_a1 : stripMat PV8_a1 = stripMat TV8_6 ^ 7 := by
    rw [← mul1 (C := PV8_a1) wf_PV8_a0 wf_PV8_q2 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_a1 69), p_PV8_a0, p_PV8_q2, ← pow_add]
  have p_PV8_a2 : stripMat PV8_a2 = stripMat TV8_6 ^ 15 := by
    rw [← mul1 (C := PV8_a2) wf_PV8_a1 wf_PV8_q3 (by bm_strips4 CFSG.KC.BM.P3A.c_PV8_a2 69), p_PV8_a1, p_PV8_q3, ← pow_add]
  exact p_PV8_a2

theorem tq_8 : bMat (treeQ' gC gD (gTU8, 3, gTV8, 15)) = stripMat QG8 := by
  unfold treeQ'
  simp only [map_mul, map_pow]
  rw [wp_u8, wp_v8, ← pw_u8, ← pw_v8]
  exact mul1 (C := QG8) wf_PU8_a0 wf_PV8_a2 (by bm_strips4 CFSG.KC.BM.P3A.c_QG8 69) 

theorem tq_eq_8 : stripMat QG8 = stripMat Q_2d :=
  cancel_A1 (by rw [mul1 (C := QGA8) wf_QG8 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_QGA8 69)]; exact (mul1 (C := QGA8) wf_Q_2d CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3A.c_qA8 69)).symm)

theorem reg_q_8 : regS 601 = treeQ' gC gD (gTU8, 3, gTV8, 15) := by
  apply bMat_injective
  rw [tq_8, tq_eq_8]
  exact vR_Q_2d

end CFSG.LeanEval.Ore.P3AG
