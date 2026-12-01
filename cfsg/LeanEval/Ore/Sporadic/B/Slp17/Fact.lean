module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.Slp17.Regs
public import LeanEval.Ore.Sporadic.B.Slp17.FWf
public import LeanEval.Ore.Sporadic.B.Slp17.FCheck

public section

namespace CFSG.LeanEval.Ore.Slp17

open CFSG.KC.BM CFSG.KC.BM.S17 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat T ^ 17 = 1 ∧ stripMat T ≠ 1 ∧ stripMat X * stripMat T = stripMat T ^ 3 * stripMat X ∧ stripMat K1 * stripMat K1 = 1 ∧ stripMat K2 * stripMat K2 = 1 ∧ stripMat K1 * stripMat K2 = stripMat K0 ∧ stripMat K2 * stripMat K1 = stripMat K0 ∧ stripMat K1 ≠ 1 ∧ stripMat K2 ≠ 1 ∧ stripMat K0 ≠ 1 ∧ stripMat T * stripMat K1 = stripMat K1 * stripMat T ∧ stripMat T * stripMat K2 = stripMat K2 * stripMat T ∧ stripMat X * stripMat K1 = stripMat K2 * stripMat X ∧ stripMat X * stripMat K2 = stripMat K1 * stripMat X ∧ stripMat A_a * stripMat W_a = stripMat T * stripMat K0 * (stripMat W_a * stripMat A_a) ∧ stripMat A_b * stripMat W_b = stripMat T * stripMat K1 * (stripMat W_b * stripMat A_b) ∧ stripMat A_b * stripMat W_c = stripMat T * stripMat K2 * (stripMat W_c * stripMat A_b) := by
  have eT2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.S17.c_T2 69)), sq]
  have eT3 : stripMat T3 = stripMat T ^ 3 := by
    rw [← (mul1 (C := T3) wf_T2 wf_T (by bm_strips4 CFSG.KC.BM.S17.c_T3 69)), eT2, ← pow_succ]
  have eT4 : stripMat T4 = stripMat T ^ 4 := by
    rw [← (mul1 (C := T4) wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S17.c_T4 69)), eT2, ← pow_add]
  have eT8 : stripMat T8 = stripMat T ^ 8 := by
    rw [← (mul1 (C := T8) wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S17.c_T8 69)), eT4, ← pow_add]
  have eT16 : stripMat T16 = stripMat T ^ 16 := by
    rw [← (mul1 (C := T16) wf_T8 wf_T8 (by bm_strips4 CFSG.KC.BM.S17.c_T16 69)), eT8, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := one1 wf_T16 wf_T (by bm_strips4 CFSG.KC.BM.S17.c_T17 69)
    rwa [eT16, ← pow_succ] at this
  · exact ne1 wf_T neT
  · rw [← eT3, (mul1 (C := PXT) wf_X wf_T (by bm_strips4 CFSG.KC.BM.S17.c_PXT 69)), (mul1 (C := PXT) wf_T3 wf_X (by bm_strips4 CFSG.KC.BM.S17.c_PXTb 69))]
  · exact one1 wf_K1 wf_K1 (by bm_strips4 CFSG.KC.BM.S17.c_sq1 69)
  · exact one1 wf_K2 wf_K2 (by bm_strips4 CFSG.KC.BM.S17.c_sq2 69)
  · exact (mul1 (C := K0) wf_K1 wf_K2 (by bm_strips4 CFSG.KC.BM.S17.c_K12 69))
  · exact (mul1 (C := K0) wf_K2 wf_K1 (by bm_strips4 CFSG.KC.BM.S17.c_K21 69))
  · exact ne1 wf_K1 neK1
  · exact ne1 wf_K2 neK2
  · exact ne1 wf_K0 neK0
  · rw [(mul1 (C := TK1) wf_T wf_K1 (by bm_strips4 CFSG.KC.BM.S17.c_TK1 69)), (mul1 (C := TK1) wf_K1 wf_T (by bm_strips4 CFSG.KC.BM.S17.c_TK1b 69))]
  · rw [(mul1 (C := TK2) wf_T wf_K2 (by bm_strips4 CFSG.KC.BM.S17.c_TK2 69)), (mul1 (C := TK2) wf_K2 wf_T (by bm_strips4 CFSG.KC.BM.S17.c_TK2b 69))]
  · rw [(mul1 (C := PXK1) wf_X wf_K1 (by bm_strips4 CFSG.KC.BM.S17.c_PXK1 69)), (mul1 (C := PXK1) wf_K2 wf_X (by bm_strips4 CFSG.KC.BM.S17.c_PXK1b 69))]
  · rw [(mul1 (C := PXK2) wf_X wf_K2 (by bm_strips4 CFSG.KC.BM.S17.c_PXK2 69)), (mul1 (C := PXK2) wf_K1 wf_X (by bm_strips4 CFSG.KC.BM.S17.c_PXK2b 69))]
  · rw [(mul1 (C := G_0) wf_T wf_K0 (by bm_strips4 CFSG.KC.BM.S17.c_G_0 69)), (mul1 (C := CAW_a) wf_A_a wf_W_a (by bm_strips4 CFSG.KC.BM.S17.c_CAW_a 69)), (mul1 (C := FWA_a) wf_W_a wf_A_a (by bm_strips4 CFSG.KC.BM.S17.c_FWA_a 69))]
    exact ((mul1 (C := CAW_a) wf_G_0 wf_FWA_a (by bm_strips4 CFSG.KC.BM.S17.c_G_a 69))).symm
  · rw [(mul1 (C := TK1) wf_T wf_K1 (by bm_strips4 CFSG.KC.BM.S17.c_TK1 69)), (mul1 (C := CAW_b) wf_A_b wf_W_b (by bm_strips4 CFSG.KC.BM.S17.c_CAW_b 69)), (mul1 (C := FWA_b) wf_W_b wf_A_b (by bm_strips4 CFSG.KC.BM.S17.c_FWA_b 69))]
    exact ((mul1 (C := CAW_b) wf_TK1 wf_FWA_b (by bm_strips4 CFSG.KC.BM.S17.c_G_b 69))).symm
  · rw [(mul1 (C := TK2) wf_T wf_K2 (by bm_strips4 CFSG.KC.BM.S17.c_TK2 69)), (mul1 (C := CAW_c) wf_A_b wf_W_c (by bm_strips4 CFSG.KC.BM.S17.c_CAW_c 69)), (mul1 (C := FWA_c) wf_W_c wf_A_b (by bm_strips4 CFSG.KC.BM.S17.c_FWA_c 69))]
    exact ((mul1 (C := CAW_c) wf_TK2 wf_FWA_c (by bm_strips4 CFSG.KC.BM.S17.c_G_c 69))).symm

open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def tB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 48
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def xB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 221
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def k1B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 76
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def k2B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 89

open CFSG.Monster.B.Primes.Native in
theorem B17_data : orderOf tB = 17 ∧ xB * tB * xB⁻¹ = tB ^ 3 ∧
    k1B * k1B = 1 ∧ k2B * k2B = 1 ∧ k1B * k2B = k2B * k1B ∧ k1B ≠ 1 ∧ k2B ≠ 1 ∧ k1B ≠ k2B ∧
    tB * k1B = k1B * tB ∧ tB * k2B = k2B * tB ∧
    xB * k1B * xB⁻¹ = k2B ∧ xB * k2B * xB⁻¹ = k1B ∧
    tB * (k1B * k2B) ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧ tB * k1B ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧ tB * k2B ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vT : bMat tB = stripMat T := hR 0 (by norm_num)
  have vX : bMat xB = stripMat X := hR 1 (by norm_num)
  have v1 : bMat k1B = stripMat K1 := hR 2 (by norm_num)
  have v2 : bMat k2B = stripMat K2 := hR 3 (by norm_num)
  have vK0 : bMat (runG prog bA₁ bA₂ 61) = stripMat K0 := hR 4 (by norm_num)
  have vAa : bMat (runG prog bA₁ bA₂ 240) = stripMat A_a := hR 5 (by norm_num)
  have vWa : bMat (runG prog bA₁ bA₂ 258) = stripMat W_a := hR 6 (by norm_num)
  have vAb : bMat (runG prog bA₁ bA₂ 27) = stripMat A_b := hR 7 (by norm_num)
  have vWb : bMat (runG prog bA₁ bA₂ 297) = stripMat W_b := hR 8 (by norm_num)
  have vWc : bMat (runG prog bA₁ bA₂ 324) = stripMat W_c := hR 9 (by norm_num)
  obtain ⟨hT, hTne, hXT, hq1, hq2, hk12, hk21, hne1, hne2, hne0, tc1, tc2, xc1, xc2, hca, hcb, hcc⟩ := facts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orderOf_of_bMat (by norm_num) (by rw [vT]; exact hT) (by rw [vT]; exact hTne)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, vT, vX]; exact hXT)
  · exact mul_self_of_bMat (by rw [v1]; exact hq1)
  · exact mul_self_of_bMat (by rw [v2]; exact hq2)
  · exact bMat_injective (by simp only [map_mul, v1, v2]; rw [hk12, hk21])
  · exact ne_one_of_bMat (by rw [v1]; exact hne1)
  · exact ne_one_of_bMat (by rw [v2]; exact hne2)
  · intro h
    apply hne0
    have : bMat k1B * bMat k2B = bMat k1B * bMat k1B := by rw [h]
    rw [v1, v2] at this
    rw [← hk12, this]
    exact hq1
  · exact comm_of_bMat (by rw [vT, v1]; exact tc1)
  · exact comm_of_bMat (by rw [vT, v2]; exact tc2)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by simp only [map_mul, vX, v1, v2]; exact xc1)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by simp only [map_mul, vX, v1, v2]; exact xc2)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 240) (b := runG prog bA₁ bA₂ 258) ?_
    exact bMat_injective (by simp only [map_mul, vAa, vWa, vT, v1, v2]; rw [hk12]; exact hca)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 27) (b := runG prog bA₁ bA₂ 297) ?_
    exact bMat_injective (by simp only [map_mul, vAb, vWb, vT, v1]; exact hcb)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 27) (b := runG prog bA₁ bA₂ 324) ?_
    exact bMat_injective (by simp only [map_mul, vAb, vWc, vT, v2]; exact hcc)

end CFSG.LeanEval.Ore.Slp17
