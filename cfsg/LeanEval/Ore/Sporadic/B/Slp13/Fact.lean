module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.Slp13.Regs
public import LeanEval.Ore.Sporadic.B.Slp13.FWf
public import LeanEval.Ore.Sporadic.B.Slp13.FCheck

public section

namespace CFSG.LeanEval.Ore.Slp13

open CFSG.KC.BM CFSG.KC.BM.S13 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat T ^ 13 = 1 ∧ stripMat T ≠ 1 ∧ stripMat X * stripMat T = stripMat T ^ 2 * stripMat X ∧ stripMat S1 * stripMat S1 = 1 ∧ stripMat S2 * stripMat S2 = 1 ∧ stripMat S3 * stripMat S3 = 1 ∧ stripMat S1 * stripMat S2 * stripMat S1 = stripMat S2 * stripMat S1 * stripMat S2 ∧ stripMat S2 * stripMat S3 * stripMat S2 = stripMat S3 * stripMat S2 * stripMat S3 ∧ stripMat S1 * stripMat S3 = stripMat S3 * stripMat S1 ∧ stripMat S1 * stripMat S3 ≠ 1 ∧ stripMat T * stripMat S1 = stripMat S1 * stripMat T ∧ stripMat T * stripMat S2 = stripMat S2 * stripMat T ∧ stripMat T * stripMat S3 = stripMat S3 * stripMat T ∧ stripMat X * stripMat S1 = stripMat S1 * stripMat X ∧ stripMat X * stripMat S2 = stripMat S2 * stripMat X ∧ stripMat X * stripMat S3 = stripMat S3 * stripMat X ∧ stripMat A_b * stripMat W_b = stripMat T * stripMat S1 * (stripMat W_b * stripMat A_b) ∧ stripMat A_a * stripMat W_a = stripMat T * (stripMat S1 * stripMat S3) * (stripMat W_a * stripMat A_a) ∧ stripMat C52 * stripMat V52 = stripMat T * (stripMat S1 * stripMat S2 * stripMat S3) * (stripMat V52 * stripMat C52) := by
  have eT2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.S13.c_T2 69)), sq]
  have eT4 : stripMat T4 = stripMat T ^ 4 := by
    rw [← (mul1 (C := T4) wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S13.c_T4 69)), eT2, ← pow_add]
  have eT8 : stripMat T8 = stripMat T ^ 8 := by
    rw [← (mul1 (C := T8) wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S13.c_T8 69)), eT4, ← pow_add]
  have eT12 : stripMat T12 = stripMat T ^ 12 := by
    rw [← (mul1 (C := T12) wf_T8 wf_T4 (by bm_strips4 CFSG.KC.BM.S13.c_T12 69)), eT8, eT4, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := one1 wf_T12 wf_T (by bm_strips4 CFSG.KC.BM.S13.c_T13 69)
    rwa [eT12, ← pow_succ] at this
  · exact ne1 wf_T neT
  · rw [← eT2, (mul1 (C := PXT) wf_X wf_T (by bm_strips4 CFSG.KC.BM.S13.c_PXT 69)), (mul1 (C := PXT) wf_T2 wf_X (by bm_strips4 CFSG.KC.BM.S13.c_PXTb 69))]
  · exact one1 wf_S1 wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_sq1 69)
  · exact one1 wf_S2 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_sq2 69)
  · exact one1 wf_S3 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_sq3 69)
  · rw [(mul1 (C := P12) wf_S1 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_P12 69)), (mul1 (C := Q12) wf_P12 wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_Q12 69)), (mul1 (C := P21) wf_S2 wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_P21 69)), (mul1 (C := Q12) wf_P21 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_Q12b 69))]
  · rw [(mul1 (C := P23) wf_S2 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_P23 69)), (mul1 (C := Q23) wf_P23 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_Q23 69)), (mul1 (C := P32) wf_S3 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_P32 69)), (mul1 (C := Q23) wf_P32 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_Q23b 69))]
  · rw [(mul1 (C := K13) wf_S1 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_K13 69)), (mul1 (C := K13) wf_S3 wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_K13b 69))]
  · rw [(mul1 (C := K13) wf_S1 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_K13 69))]
    exact ne1 wf_K13 neK13
  · rw [(mul1 (C := TS1) wf_T wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_TS1 69)), (mul1 (C := TS1) wf_S1 wf_T (by bm_strips4 CFSG.KC.BM.S13.c_TS1b 69))]
  · rw [(mul1 (C := TS2) wf_T wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_TS2 69)), (mul1 (C := TS2) wf_S2 wf_T (by bm_strips4 CFSG.KC.BM.S13.c_TS2b 69))]
  · rw [(mul1 (C := TS3) wf_T wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_TS3 69)), (mul1 (C := TS3) wf_S3 wf_T (by bm_strips4 CFSG.KC.BM.S13.c_TS3b 69))]
  · rw [(mul1 (C := XS1) wf_X wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_XS1 69)), (mul1 (C := XS1) wf_S1 wf_X (by bm_strips4 CFSG.KC.BM.S13.c_XS1b 69))]
  · rw [(mul1 (C := XS2) wf_X wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_XS2 69)), (mul1 (C := XS2) wf_S2 wf_X (by bm_strips4 CFSG.KC.BM.S13.c_XS2b 69))]
  · rw [(mul1 (C := XS3) wf_X wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_XS3 69)), (mul1 (C := XS3) wf_S3 wf_X (by bm_strips4 CFSG.KC.BM.S13.c_XS3b 69))]
  · rw [(mul1 (C := G1) wf_T wf_S1 (by bm_strips4 CFSG.KC.BM.S13.c_G1 69)), (mul1 (C := CAW_b) wf_A_b wf_W_b (by bm_strips4 CFSG.KC.BM.S13.c_CAW_b 69)), (mul1 (C := FWA_b) wf_W_b wf_A_b (by bm_strips4 CFSG.KC.BM.S13.c_FWA_b 69))]
    exact ((mul1 (C := CAW_b) wf_G1 wf_FWA_b (by bm_strips4 CFSG.KC.BM.S13.c_G_b 69))).symm
  · rw [(mul1 (C := K13) wf_S1 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_K13 69)), (mul1 (C := G2) wf_T wf_K13 (by bm_strips4 CFSG.KC.BM.S13.c_G2 69)), (mul1 (C := CAW_a) wf_A_a wf_W_a (by bm_strips4 CFSG.KC.BM.S13.c_CAW_a 69)), (mul1 (C := FWA_a) wf_W_a wf_A_a (by bm_strips4 CFSG.KC.BM.S13.c_FWA_a 69))]
    exact ((mul1 (C := CAW_a) wf_G2 wf_FWA_a (by bm_strips4 CFSG.KC.BM.S13.c_G_a 69))).symm
  · rw [(mul1 (C := P12) wf_S1 wf_S2 (by bm_strips4 CFSG.KC.BM.S13.c_P12 69)), (mul1 (C := S123) wf_P12 wf_S3 (by bm_strips4 CFSG.KC.BM.S13.c_S123 69)), (mul1 (C := G3) wf_T wf_S123 (by bm_strips4 CFSG.KC.BM.S13.c_G3 69)), (mul1 (C := CC_c) wf_C52 wf_V52 (by bm_strips4 CFSG.KC.BM.S13.c_CC_c 69)), (mul1 (C := FF_c) wf_V52 wf_C52 (by bm_strips4 CFSG.KC.BM.S13.c_FF_c 69))]
    exact ((mul1 (C := CC_c) wf_G3 wf_FF_c (by bm_strips4 CFSG.KC.BM.S13.c_G_c 69))).symm

open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def tB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 160
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def xB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 219
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def s1B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 68
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def s2B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 82
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def s3B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 98

open CFSG.Monster.B.Primes.Native in
theorem B13_data : orderOf tB = 13 ∧ xB * tB * xB⁻¹ = tB ^ 2 ∧
    s1B * s1B = 1 ∧ s2B * s2B = 1 ∧ s3B * s3B = 1 ∧ s1B * s2B * s1B = s2B * s1B * s2B ∧
    s2B * s3B * s2B = s3B * s2B * s3B ∧ s1B * s3B = s3B * s1B ∧ s1B * s3B ≠ 1 ∧
    tB * s1B = s1B * tB ∧ tB * s2B = s2B * tB ∧ tB * s3B = s3B * tB ∧
    xB * s1B = s1B * xB ∧ xB * s2B = s2B * xB ∧ xB * s3B = s3B * xB ∧
    tB * s1B ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧
    tB * (s1B * s3B) ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧
    tB * (s1B * s2B * s3B) ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vT : bMat tB = stripMat T := hR 0 (by norm_num)
  have vX : bMat xB = stripMat X := hR 1 (by norm_num)
  have v1 : bMat s1B = stripMat S1 := hR 2 (by norm_num)
  have v2 : bMat s2B = stripMat S2 := hR 3 (by norm_num)
  have v3 : bMat s3B = stripMat S3 := hR 4 (by norm_num)
  have vAb : bMat (runG prog bA₁ bA₂ 139) = stripMat A_b := hR 5 (by norm_num)
  have vWb : bMat (runG prog bA₁ bA₂ 388) = stripMat W_b := hR 6 (by norm_num)
  have vAa : bMat (runG prog bA₁ bA₂ 397) = stripMat A_a := hR 7 (by norm_num)
  have vWa : bMat (runG prog bA₁ bA₂ 472) = stripMat W_a := hR 8 (by norm_num)
  have vC : bMat (runG prog bA₁ bA₂ 515) = stripMat C52 := hR 9 (by norm_num)
  have vV : bMat (runG prog bA₁ bA₂ 487) = stripMat V52 := hR 10 (by norm_num)
  obtain ⟨hT, hTne, hXT, hq1, hq2, hq3, hb12, hb23, hc13, hne13, tc1, tc2, tc3, xc1, xc2, xc3, hcb, hca, hc52⟩ := facts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orderOf_of_bMat (by norm_num) (by rw [vT]; exact hT) (by rw [vT]; exact hTne)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, vT, vX]; exact hXT)
  · exact mul_self_of_bMat (by rw [v1]; exact hq1)
  · exact mul_self_of_bMat (by rw [v2]; exact hq2)
  · exact mul_self_of_bMat (by rw [v3]; exact hq3)
  · exact bMat_injective (by simp only [map_mul, v1, v2]; exact hb12)
  · exact bMat_injective (by simp only [map_mul, v2, v3]; exact hb23)
  · exact comm_of_bMat (by rw [v1, v3]; exact hc13)
  · exact ne_one_of_bMat (by rw [map_mul, v1, v3]; exact hne13)
  · exact comm_of_bMat (by rw [vT, v1]; exact tc1)
  · exact comm_of_bMat (by rw [vT, v2]; exact tc2)
  · exact comm_of_bMat (by rw [vT, v3]; exact tc3)
  · exact comm_of_bMat (by rw [vX, v1]; exact xc1)
  · exact comm_of_bMat (by rw [vX, v2]; exact xc2)
  · exact comm_of_bMat (by rw [vX, v3]; exact xc3)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 139) (b := runG prog bA₁ bA₂ 388) ?_
    exact bMat_injective (by simp only [map_mul, vAb, vWb, vT, v1]; exact hcb)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 397) (b := runG prog bA₁ bA₂ 472) ?_
    exact bMat_injective (by simp only [map_mul, vAa, vWa, vT, v1, v3]; exact hca)
  · refine mem_commutatorSet_of_mul_eq (a := runG prog bA₁ bA₂ 515) (b := runG prog bA₁ bA₂ 487) ?_
    exact bMat_injective (by simp only [map_mul, vC, vV, vT, v1, v2, v3]; exact hc52)

theorem B13_data_ok : ∃ t x s1 s2 s3 : CFSG.Blueprint.NativeSporadic.B, orderOf t = 13 ∧ x * t * x⁻¹ = t ^ 2 ∧
    s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ s3 * s3 = 1 ∧ s1 * s2 * s1 = s2 * s1 * s2 ∧ s2 * s3 * s2 = s3 * s2 * s3 ∧
    s1 * s3 = s3 * s1 ∧ s1 * s3 ≠ 1 ∧ t * s1 = s1 * t ∧ t * s2 = s2 * t ∧ t * s3 = s3 * t ∧
    x * s1 = s1 * x ∧ x * s2 = s2 * x ∧ x * s3 = s3 * x ∧
    t * s1 ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧
    t * (s1 * s3) ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B ∧
    t * (s1 * s2 * s3) ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B :=
  ⟨tB, xB, s1B, s2B, s3B, B13_data⟩

end CFSG.LeanEval.Ore.Slp13
