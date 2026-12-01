module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Glue
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.P3A.SrFact
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.SrG0F
public import LeanEval.Ore.Sporadic.B.P3A.SrGRC0
public import LeanEval.Ore.Sporadic.B.P3A.SrGRC1
public import LeanEval.Ore.Sporadic.B.P3A.SrGRC2
public import LeanEval.Ore.Sporadic.B.P3A.SrGRC3
public import LeanEval.Ore.Sporadic.B.P3A.SrGRC4
public import LeanEval.Ore.Sporadic.B.P3A.SrGRW

public section

namespace CFSG.LeanEval.Ore.P3AGR

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.KC.BM.P3AR CFSG.LeanEval.Ore.P3AG CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_RB0 : bMat (wordProd (img2 gC gB) gRB0) = stripMat v142 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB0 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat v142 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 1 := by
    have : (gRB0).length = 1 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm

theorem rel_0 : (wordProd (img2 gC gB) gRB0) ^ 2 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB0, map_one]
  have pone : stripMat v142 ^ 2 = 1 := by
    have := one1 wf_v142 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP0_one 69)
    first
    | (rw [← pow_add] at this; exact this)
    | (rw [← sq] at this; exact this)
  exact pone

theorem wp_RB1 : bMat (wordProd (img2 gC gB) gRB1) = stripMat BW_13 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB1 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat BW_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 1 := by
    have : (gRB1).length = 1 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm

theorem rel_1 : (wordProd (img2 gC gB) gRB1) ^ 13 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB1, map_one]
  have p_BW_13 : stripMat BW_13 = stripMat BW_13 ^ 1 := (pow_one _).symm
  have p_RP1_q1 : stripMat RP1_q1 = stripMat BW_13 ^ 2 := by
    rw [← mul1 (C := RP1_q1) wf_BW_13 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP1_q1 69), sq]
  have p_RP1_q2 : stripMat RP1_q2 = stripMat BW_13 ^ 4 := by
    rw [← mul1 (C := RP1_q2) wf_RP1_q1 wf_RP1_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP1_q2 69), p_RP1_q1, ← pow_add] <;> simp
  have p_RP1_q3 : stripMat RP1_q3 = stripMat BW_13 ^ 8 := by
    rw [← mul1 (C := RP1_q3) wf_RP1_q2 wf_RP1_q2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP1_q3 69), p_RP1_q2, ← pow_add] <;> simp
  have p_RP1_a0 : stripMat RP1_a0 = stripMat BW_13 ^ 5 := by
    rw [← mul1 (C := RP1_a0) wf_BW_13 wf_RP1_q2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP1_a0 69), p_BW_13, p_RP1_q2, ← pow_add] <;> simp
  have pone : stripMat BW_13 ^ 13 = 1 := by
    have := one1 wf_RP1_a0 wf_RP1_q3 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP1_one 69)
    rw [p_RP1_a0, p_RP1_q3, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB2 : bMat (wordProd (img2 gC gB) gRB2) = stripMat RB2_2 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB2 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat v142 | 2 => stripMat RB2_2 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 2 := by
    have : (gRB2).length = 2 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_v142 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB2_2 69)).symm

theorem rel_2 : (wordProd (img2 gC gB) gRB2) ^ 11 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB2, map_one]
  have p_RB2_2 : stripMat RB2_2 = stripMat RB2_2 ^ 1 := (pow_one _).symm
  have p_RP2_q1 : stripMat RP2_q1 = stripMat RB2_2 ^ 2 := by
    rw [← mul1 (C := RP2_q1) wf_RB2_2 wf_RB2_2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP2_q1 69), sq]
  have p_RP2_q2 : stripMat RP2_q2 = stripMat RB2_2 ^ 4 := by
    rw [← mul1 (C := RP2_q2) wf_RP2_q1 wf_RP2_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP2_q2 69), p_RP2_q1, ← pow_add] <;> simp
  have p_RP2_q3 : stripMat RP2_q3 = stripMat RB2_2 ^ 8 := by
    rw [← mul1 (C := RP2_q3) wf_RP2_q2 wf_RP2_q2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP2_q3 69), p_RP2_q2, ← pow_add] <;> simp
  have p_RP2_a0 : stripMat RP2_a0 = stripMat RB2_2 ^ 3 := by
    rw [← mul1 (C := RP2_a0) wf_RB2_2 wf_RP2_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP2_a0 69), p_RB2_2, p_RP2_q1, ← pow_add] <;> simp
  have pone : stripMat RB2_2 ^ 11 = 1 := by
    have := one1 wf_RP2_a0 wf_RP2_q3 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP2_one 69)
    rw [p_RP2_a0, p_RP2_q3, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB3 : bMat (wordProd (img2 gC gB) gRB3) = stripMat RB3_3 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB3 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat v142 | 2 => stripMat RB2_2 | 3 => stripMat RB3_3 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 3 := by
    have : (gRB3).length = 3 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_v142 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB2_2 69)).symm
  · exact (mul1 wf_RB2_2 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB3_3 69)).symm

theorem rel_3 : (wordProd (img2 gC gB) gRB3) ^ 21 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB3, map_one]
  have p_RB3_3 : stripMat RB3_3 = stripMat RB3_3 ^ 1 := (pow_one _).symm
  have p_RP3_q1 : stripMat RP3_q1 = stripMat RB3_3 ^ 2 := by
    rw [← mul1 (C := RP3_q1) wf_RB3_3 wf_RB3_3 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_q1 69), sq]
  have p_RP3_q2 : stripMat RP3_q2 = stripMat RB3_3 ^ 4 := by
    rw [← mul1 (C := RP3_q2) wf_RP3_q1 wf_RP3_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_q2 69), p_RP3_q1, ← pow_add] <;> simp
  have p_RP3_q3 : stripMat RP3_q3 = stripMat RB3_3 ^ 8 := by
    rw [← mul1 (C := RP3_q3) wf_RP3_q2 wf_RP3_q2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_q3 69), p_RP3_q2, ← pow_add] <;> simp
  have p_RP3_q4 : stripMat RP3_q4 = stripMat RB3_3 ^ 16 := by
    rw [← mul1 (C := RP3_q4) wf_RP3_q3 wf_RP3_q3 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_q4 69), p_RP3_q3, ← pow_add] <;> simp
  have p_RP3_a0 : stripMat RP3_a0 = stripMat RB3_3 ^ 5 := by
    rw [← mul1 (C := RP3_a0) wf_RB3_3 wf_RP3_q2 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_a0 69), p_RB3_3, p_RP3_q2, ← pow_add] <;> simp
  have pone : stripMat RB3_3 ^ 21 = 1 := by
    have := one1 wf_RP3_a0 wf_RP3_q4 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP3_one 69)
    rw [p_RP3_a0, p_RP3_q4, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB4 : bMat (wordProd (img2 gC gB) gRB4) = stripMat RB4_4 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB4 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB4_3 | 4 => stripMat RB4_4 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 4 := by
    have : (gRB4).length = 4 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_3 69)).symm
  · exact (mul1 wf_RB4_3 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_4 69)).symm

theorem rel_4 : (wordProd (img2 gC gB) gRB4) ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB4, map_one]
  have p_RB4_4 : stripMat RB4_4 = stripMat RB4_4 ^ 1 := (pow_one _).symm
  have p_RP4_q1 : stripMat RP4_q1 = stripMat RB4_4 ^ 2 := by
    rw [← mul1 (C := RP4_q1) wf_RB4_4 wf_RB4_4 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP4_q1 69), sq]
  have pone : stripMat RB4_4 ^ 3 = 1 := by
    have := one1 wf_RB4_4 wf_RP4_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP4_one 69)
    rw [p_RB4_4, p_RP4_q1, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB5 : bMat (wordProd (img2 gC gB) gRB5) = stripMat RB5_6 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB5 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB5_4 | 5 => stripMat RB5_5 | 6 => stripMat RB5_6 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 6 := by
    have : (gRB5).length = 6 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_4 69)).symm
  · exact (mul1 wf_RB5_4 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_5 69)).symm
  · exact (mul1 wf_RB5_5 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_6 69)).symm

theorem rel_5 : (wordProd (img2 gC gB) gRB5) ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB5, map_one]
  have p_RB5_6 : stripMat RB5_6 = stripMat RB5_6 ^ 1 := (pow_one _).symm
  have p_RP5_q1 : stripMat RP5_q1 = stripMat RB5_6 ^ 2 := by
    rw [← mul1 (C := RP5_q1) wf_RB5_6 wf_RB5_6 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP5_q1 69), sq]
  have pone : stripMat RB5_6 ^ 3 = 1 := by
    have := one1 wf_RB5_6 wf_RP5_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP5_one 69)
    rw [p_RB5_6, p_RP5_q1, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB6 : bMat (wordProd (img2 gC gB) gRB6) = stripMat RB6_8 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB6 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB6_4 | 5 => stripMat RB6_5 | 6 => stripMat RB6_6 | 7 => stripMat RB6_7 | 8 => stripMat RB6_8 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 8 := by
    have : (gRB6).length = 8 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_4 69)).symm
  · exact (mul1 wf_RB6_4 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_5 69)).symm
  · exact (mul1 wf_RB6_5 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_6 69)).symm
  · exact (mul1 wf_RB6_6 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_7 69)).symm
  · exact (mul1 wf_RB6_7 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_8 69)).symm

theorem rel_6 : (wordProd (img2 gC gB) gRB6) ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB6, map_one]
  have p_RB6_8 : stripMat RB6_8 = stripMat RB6_8 ^ 1 := (pow_one _).symm
  have p_RP6_q1 : stripMat RP6_q1 = stripMat RB6_8 ^ 2 := by
    rw [← mul1 (C := RP6_q1) wf_RB6_8 wf_RB6_8 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP6_q1 69), sq]
  have pone : stripMat RB6_8 ^ 3 = 1 := by
    have := one1 wf_RB6_8 wf_RP6_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP6_one 69)
    rw [p_RB6_8, p_RP6_q1, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB7 : bMat (wordProd (img2 gC gB) gRB7) = stripMat RB7_10 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB7 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB6_4 | 5 => stripMat RB7_5 | 6 => stripMat RB7_6 | 7 => stripMat RB7_7 | 8 => stripMat RB7_8 | 9 => stripMat RB7_9 | 10 => stripMat RB7_10 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 10 := by
    have : (gRB7).length = 10 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_4 69)).symm
  · exact (mul1 wf_RB6_4 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_5 69)).symm
  · exact (mul1 wf_RB7_5 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_6 69)).symm
  · exact (mul1 wf_RB7_6 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_7 69)).symm
  · exact (mul1 wf_RB7_7 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_8 69)).symm
  · exact (mul1 wf_RB7_8 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_9 69)).symm
  · exact (mul1 wf_RB7_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_10 69)).symm

theorem rel_7 : (wordProd (img2 gC gB) gRB7) ^ 2 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB7, map_one]
  have pone : stripMat RB7_10 ^ 2 = 1 := by
    have := one1 wf_RB7_10 wf_RB7_10 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP7_one 69)
    first
    | (rw [← pow_add] at this; exact this)
    | (rw [← sq] at this; exact this)
  exact pone

theorem wp_RB8 : bMat (wordProd (img2 gC gB) gRB8) = stripMat RB8_12 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB8 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB6_4 | 5 => stripMat RB7_5 | 6 => stripMat RB8_6 | 7 => stripMat RB8_7 | 8 => stripMat RB8_8 | 9 => stripMat RB8_9 | 10 => stripMat RB8_10 | 11 => stripMat RB8_11 | 12 => stripMat RB8_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gRB8).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_4 69)).symm
  · exact (mul1 wf_RB6_4 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_5 69)).symm
  · exact (mul1 wf_RB7_5 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_6 69)).symm
  · exact (mul1 wf_RB8_6 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_7 69)).symm
  · exact (mul1 wf_RB8_7 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_8 69)).symm
  · exact (mul1 wf_RB8_8 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_9 69)).symm
  · exact (mul1 wf_RB8_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_10 69)).symm
  · exact (mul1 wf_RB8_10 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_11 69)).symm
  · exact (mul1 wf_RB8_11 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_12 69)).symm

theorem rel_8 : (wordProd (img2 gC gB) gRB8) ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB8, map_one]
  have p_RB8_12 : stripMat RB8_12 = stripMat RB8_12 ^ 1 := (pow_one _).symm
  have p_RP8_q1 : stripMat RP8_q1 = stripMat RB8_12 ^ 2 := by
    rw [← mul1 (C := RP8_q1) wf_RB8_12 wf_RB8_12 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP8_q1 69), sq]
  have pone : stripMat RB8_12 ^ 3 = 1 := by
    have := one1 wf_RB8_12 wf_RP8_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP8_one 69)
    rw [p_RB8_12, p_RP8_q1, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB9 : bMat (wordProd (img2 gC gB) gRB9) = stripMat RB9_10 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB9 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB9_4 | 5 => stripMat RB9_5 | 6 => stripMat RB9_6 | 7 => stripMat RB9_7 | 8 => stripMat RB9_8 | 9 => stripMat RB9_9 | 10 => stripMat RB9_10 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 10 := by
    have : (gRB9).length = 10 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_4 69)).symm
  · exact (mul1 wf_RB9_4 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_5 69)).symm
  · exact (mul1 wf_RB9_5 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_6 69)).symm
  · exact (mul1 wf_RB9_6 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_7 69)).symm
  · exact (mul1 wf_RB9_7 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_8 69)).symm
  · exact (mul1 wf_RB9_8 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_9 69)).symm
  · exact (mul1 wf_RB9_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB9_10 69)).symm

theorem rel_9 : (wordProd (img2 gC gB) gRB9) ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB9, map_one]
  have p_RB9_10 : stripMat RB9_10 = stripMat RB9_10 ^ 1 := (pow_one _).symm
  have p_RP9_q1 : stripMat RP9_q1 = stripMat RB9_10 ^ 2 := by
    rw [← mul1 (C := RP9_q1) wf_RB9_10 wf_RB9_10 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP9_q1 69), sq]
  have pone : stripMat RB9_10 ^ 3 = 1 := by
    have := one1 wf_RB9_10 wf_RP9_q1 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP9_one 69)
    rw [p_RB9_10, p_RP9_q1, ← pow_add] at this
    exact this
  exact pone

theorem wp_RB10 : bMat (wordProd (img2 gC gB) gRB10) = stripMat RB10_10 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB10 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB10_2 | 3 => stripMat RB10_3 | 4 => stripMat RB10_4 | 5 => stripMat RB10_5 | 6 => stripMat RB10_6 | 7 => stripMat RB10_7 | 8 => stripMat RB10_8 | 9 => stripMat RB10_9 | 10 => stripMat RB10_10 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 10 := by
    have : (gRB10).length = 10 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_2 69)).symm
  · exact (mul1 wf_RB10_2 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_3 69)).symm
  · exact (mul1 wf_RB10_3 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_4 69)).symm
  · exact (mul1 wf_RB10_4 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_5 69)).symm
  · exact (mul1 wf_RB10_5 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_6 69)).symm
  · exact (mul1 wf_RB10_6 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_7 69)).symm
  · exact (mul1 wf_RB10_7 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_8 69)).symm
  · exact (mul1 wf_RB10_8 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_9 69)).symm
  · exact (mul1 wf_RB10_9 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB10_10 69)).symm

theorem rel_10 : (wordProd (img2 gC gB) gRB10) ^ 2 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB10, map_one]
  have pone : stripMat RB10_10 ^ 2 = 1 := by
    have := one1 wf_RB10_10 wf_RB10_10 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP10_one 69)
    first
    | (rw [← pow_add] at this; exact this)
    | (rw [← sq] at this; exact this)
  exact pone

theorem wp_RB11 : bMat (wordProd (img2 gC gB) gRB11) = stripMat RB11_16 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB11 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB6_4 | 5 => stripMat RB7_5 | 6 => stripMat RB8_6 | 7 => stripMat RB11_7 | 8 => stripMat RB11_8 | 9 => stripMat RB11_9 | 10 => stripMat RB11_10 | 11 => stripMat RB11_11 | 12 => stripMat RB11_12 | 13 => stripMat RB11_13 | 14 => stripMat RB11_14 | 15 => stripMat RB11_15 | 16 => stripMat RB11_16 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 16 := by
    have : (gRB11).length = 16 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_4 69)).symm
  · exact (mul1 wf_RB6_4 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_5 69)).symm
  · exact (mul1 wf_RB7_5 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_6 69)).symm
  · exact (mul1 wf_RB8_6 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_7 69)).symm
  · exact (mul1 wf_RB11_7 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_8 69)).symm
  · exact (mul1 wf_RB11_8 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_9 69)).symm
  · exact (mul1 wf_RB11_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_10 69)).symm
  · exact (mul1 wf_RB11_10 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_11 69)).symm
  · exact (mul1 wf_RB11_11 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_12 69)).symm
  · exact (mul1 wf_RB11_12 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_13 69)).symm
  · exact (mul1 wf_RB11_13 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_14 69)).symm
  · exact (mul1 wf_RB11_14 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_15 69)).symm
  · exact (mul1 wf_RB11_15 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_16 69)).symm

theorem rel_11 : (wordProd (img2 gC gB) gRB11) ^ 2 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB11, map_one]
  have pone : stripMat RB11_16 ^ 2 = 1 := by
    have := one1 wf_RB11_16 wf_RB11_16 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP11_one 69)
    first
    | (rw [← pow_add] at this; exact this)
    | (rw [← sq] at this; exact this)
  exact pone

theorem wp_RB12 : bMat (wordProd (img2 gC gB) gRB12) = stripMat RB12_18 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gRB12 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat RB4_2 | 3 => stripMat RB5_3 | 4 => stripMat RB6_4 | 5 => stripMat RB7_5 | 6 => stripMat RB8_6 | 7 => stripMat RB11_7 | 8 => stripMat RB11_8 | 9 => stripMat RB12_9 | 10 => stripMat RB12_10 | 11 => stripMat RB12_11 | 12 => stripMat RB12_12 | 13 => stripMat RB12_13 | 14 => stripMat RB12_14 | 15 => stripMat RB12_15 | 16 => stripMat RB12_16 | 17 => stripMat RB12_17 | 18 => stripMat RB12_18 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 18 := by
    have : (gRB12).length = 18 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB4_2 69)).symm
  · exact (mul1 wf_RB4_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB5_3 69)).symm
  · exact (mul1 wf_RB5_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB6_4 69)).symm
  · exact (mul1 wf_RB6_4 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB7_5 69)).symm
  · exact (mul1 wf_RB7_5 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB8_6 69)).symm
  · exact (mul1 wf_RB8_6 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_7 69)).symm
  · exact (mul1 wf_RB11_7 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB11_8 69)).symm
  · exact (mul1 wf_RB11_8 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_9 69)).symm
  · exact (mul1 wf_RB12_9 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_10 69)).symm
  · exact (mul1 wf_RB12_10 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_11 69)).symm
  · exact (mul1 wf_RB12_11 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_12 69)).symm
  · exact (mul1 wf_RB12_12 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_13 69)).symm
  · exact (mul1 wf_RB12_13 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_14 69)).symm
  · exact (mul1 wf_RB12_14 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_15 69)).symm
  · exact (mul1 wf_RB12_15 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_16 69)).symm
  · exact (mul1 wf_RB12_16 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_17 69)).symm
  · exact (mul1 wf_RB12_17 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_RB12_18 69)).symm

theorem rel_12 : (wordProd (img2 gC gB) gRB12) ^ 2 = 1 := by
  apply bMat_injective
  rw [map_pow, wp_RB12, map_one]
  have pone : stripMat RB12_18 ^ 2 = 1 := by
    have := one1 wf_RB12_18 wf_RB12_18 (by bm_strips4 CFSG.KC.BM.P3AR.c_RP12_one 69)
    first
    | (rw [← pow_add] at this; exact this)
    | (rw [← sq] at this; exact this)
  exact pone

theorem relBlocks_hold : ∀ s ∈ gRel, (wordProd (img2 gC gB) s.1) ^ s.2 = 1 := by
  intro s hs
  simp only [gRel, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · rw [h0]; exact rel_0
  · rw [h1]; exact rel_1
  · rw [h2]; exact rel_2
  · rw [h3]; exact rel_3
  · rw [h4]; exact rel_4
  · rw [h5]; exact rel_5
  · rw [h6]; exact rel_6
  · rw [h7]; exact rel_7
  · rw [h8]; exact rel_8
  · rw [h9]; exact rel_9
  · rw [h10]; exact rel_10
  · rw [h11]; exact rel_11
  · rw [h12]; exact rel_12

end CFSG.LeanEval.Ore.P3AGR
