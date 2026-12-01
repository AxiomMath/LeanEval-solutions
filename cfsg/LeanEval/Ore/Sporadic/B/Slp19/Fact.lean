module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.Slp19.Regs
public import LeanEval.Ore.Sporadic.B.Slp19.FWf
public import LeanEval.Ore.Sporadic.B.Slp19.FCheck

public section

namespace CFSG.LeanEval.Ore.Slp19

open CFSG.KC.BM CFSG.KC.BM.S19 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat T ^ 19 = 1 ∧ stripMat T ≠ 1 ∧ stripMat X * stripMat T = stripMat T ^ 2 * stripMat X ∧
    stripMat W ^ 38 = 1 ∧ stripMat W ^ 19 ≠ 1 ∧ stripMat W ^ 2 ≠ 1 ∧
    stripMat A * stripMat B = stripMat B * stripMat A * stripMat W := by
  have eT2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.S19.c_T2 69)), sq]
  have eT4 : stripMat T4 = stripMat T ^ 4 := by
    rw [← (mul1 (C := T4) wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S19.c_T4 69)), eT2, ← pow_add]
  have eT8 : stripMat T8 = stripMat T ^ 8 := by
    rw [← (mul1 (C := T8) wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S19.c_T8 69)), eT4, ← pow_add]
  have eT16 : stripMat T16 = stripMat T ^ 16 := by
    rw [← (mul1 (C := T16) wf_T8 wf_T8 (by bm_strips4 CFSG.KC.BM.S19.c_T16 69)), eT8, ← pow_add]
  have eT18 : stripMat T18 = stripMat T ^ 18 := by
    rw [← (mul1 (C := T18) wf_T16 wf_T2 (by bm_strips4 CFSG.KC.BM.S19.c_T18 69)), eT16, eT2, ← pow_add]
  have eW2 : stripMat W2 = stripMat W ^ 2 := by
    rw [← (mul1 (C := W2) wf_W wf_W (by bm_strips4 CFSG.KC.BM.S19.c_W2 69)), sq]
  have eW4 : stripMat W4 = stripMat W ^ 4 := by
    rw [← (mul1 (C := W4) wf_W2 wf_W2 (by bm_strips4 CFSG.KC.BM.S19.c_W4 69)), eW2, ← pow_add]
  have eW8 : stripMat W8 = stripMat W ^ 8 := by
    rw [← (mul1 (C := W8) wf_W4 wf_W4 (by bm_strips4 CFSG.KC.BM.S19.c_W8 69)), eW4, ← pow_add]
  have eW16 : stripMat W16 = stripMat W ^ 16 := by
    rw [← (mul1 (C := W16) wf_W8 wf_W8 (by bm_strips4 CFSG.KC.BM.S19.c_W16 69)), eW8, ← pow_add]
  have eW18 : stripMat W18 = stripMat W ^ 18 := by
    rw [← (mul1 (C := W18) wf_W16 wf_W2 (by bm_strips4 CFSG.KC.BM.S19.c_W18 69)), eW16, eW2, ← pow_add]
  have eW19 : stripMat W19 = stripMat W ^ 19 := by
    rw [← (mul1 (C := W19) wf_W18 wf_W (by bm_strips4 CFSG.KC.BM.S19.c_W19 69)), eW18, ← pow_succ]
  have eW32 : stripMat W32 = stripMat W ^ 32 := by
    rw [← (mul1 (C := W32) wf_W16 wf_W16 (by bm_strips4 CFSG.KC.BM.S19.c_W32 69)), eW16, ← pow_add]
  have eW36 : stripMat W36 = stripMat W ^ 36 := by
    rw [← (mul1 (C := W36) wf_W32 wf_W4 (by bm_strips4 CFSG.KC.BM.S19.c_W36 69)), eW32, eW4, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ne1 wf_T neT, ?_, ?_, ?_, ?_, ?_⟩
  · have := one1 wf_T18 wf_T (by bm_strips4 CFSG.KC.BM.S19.c_T19 69)
    rwa [eT18, ← pow_succ] at this
  · rw [← eT2, (mul1 (C := PXT) wf_X wf_T (by bm_strips4 CFSG.KC.BM.S19.c_PXT 69)), (mul1 (C := PXT) wf_T2 wf_X (by bm_strips4 CFSG.KC.BM.S19.c_PXTb 69))]
  · have := one1 wf_W36 wf_W2 (by bm_strips4 CFSG.KC.BM.S19.c_W38 69)
    rwa [eW36, eW2, ← pow_add] at this
  · rw [← eW19]; exact ne1 wf_W19 neW19
  · rw [← eW2]; exact ne1 wf_W2 neW2
  · rw [(mul1 (C := CAB) wf_A wf_B (by bm_strips4 CFSG.KC.BM.S19.c_CAB 69)), (mul1 (C := FBA) wf_B wf_A (by bm_strips4 CFSG.KC.BM.S19.c_FBA 69))]
    exact ((mul1 (C := CAB) wf_FBA wf_W (by bm_strips4 CFSG.KC.BM.S19.c_G 69))).symm

open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def tB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 57
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def xB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 96
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def aB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 362
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def bB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 363
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def wB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 369

theorem B19_data : orderOf tB = 19 ∧ xB * tB * xB⁻¹ = tB ^ 2 ∧ orderOf wB = 38 ∧
    wB ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vT : bMat tB = stripMat T := hR 0 (by norm_num)
  have vX : bMat xB = stripMat X := hR 1 (by norm_num)
  have vA : bMat aB = stripMat A := hR 2 (by norm_num)
  have vB : bMat bB = stripMat B := hR 3 (by norm_num)
  have vW : bMat wB = stripMat W := hR 4 (by norm_num)
  obtain ⟨hT, hTne, hXT, hW, hW19, hW2, hAB⟩ := facts
  have hord : orderOf tB = 19 := orderOf_of_bMat (by norm_num) (by rw [vT]; exact hT) (by rw [vT]; exact hTne)
  have hconj : xB * tB * xB⁻¹ = tB ^ 2 := by
    rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, vT, vX]; exact hXT)
  have hpow : wB ^ 38 = 1 := pow_of_bMat (by rw [vW]; exact hW)
  have hne2 : wB ^ 2 ≠ 1 := ne_one_of_bMat (by rw [map_pow, vW]; exact hW2)
  have hne19 : wB ^ 19 ≠ 1 := ne_one_of_bMat (by rw [map_pow, vW]; exact hW19)
  have hord38 : orderOf wB = 38 := orderOf_eq_38 hpow hne2 hne19
  have hcomm : aB * bB = bB * aB * wB :=
    bMat_injective (by simp only [map_mul, vA, vB, vW]; exact hAB)
  exact ⟨hord, hconj, hord38, mem_commutatorSet_of_mul_eq_inv hcomm⟩

theorem B19_dataW_ok : ∃ t x w : CFSG.Blueprint.NativeSporadic.B, orderOf t = 19 ∧ x * t * x⁻¹ = t ^ 2 ∧
    orderOf w = 38 ∧ w ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B :=
  ⟨tB, xB, wB, B19_data⟩

end CFSG.LeanEval.Ore.Slp19
