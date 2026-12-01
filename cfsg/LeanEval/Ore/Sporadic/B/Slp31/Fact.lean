module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Slp31.Regs
public import LeanEval.Ore.Sporadic.B.Slp31.FWf
public import LeanEval.Ore.Sporadic.B.Slp31.FCheck

public section

namespace CFSG.LeanEval.Ore.Slp31

open CFSG.KC.BM CFSG.KC.BM.S31 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat T ^ 31 = 1 ∧ stripMat T ≠ 1 ∧ stripMat X * stripMat T = stripMat T ^ 9 * stripMat X := by
  have e2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.S31.c_T2 69)), sq]
  have e4 : stripMat T4 = stripMat T ^ 4 := by
    rw [← (mul1 (C := T4) wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S31.c_T4 69)), e2, ← pow_add]
  have e8 : stripMat T8 = stripMat T ^ 8 := by
    rw [← (mul1 (C := T8) wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S31.c_T8 69)), e4, ← pow_add]
  have e16 : stripMat T16 = stripMat T ^ 16 := by
    rw [← (mul1 (C := T16) wf_T8 wf_T8 (by bm_strips4 CFSG.KC.BM.S31.c_T16 69)), e8, ← pow_add]
  have e24 : stripMat T24 = stripMat T ^ 24 := by
    rw [← (mul1 (C := T24) wf_T16 wf_T8 (by bm_strips4 CFSG.KC.BM.S31.c_T24 69)), e16, e8, ← pow_add]
  have e28 : stripMat T28 = stripMat T ^ 28 := by
    rw [← (mul1 (C := T28) wf_T24 wf_T4 (by bm_strips4 CFSG.KC.BM.S31.c_T28 69)), e24, e4, ← pow_add]
  have e30 : stripMat T30 = stripMat T ^ 30 := by
    rw [← (mul1 (C := T30) wf_T28 wf_T2 (by bm_strips4 CFSG.KC.BM.S31.c_T30 69)), e28, e2, ← pow_add]
  have e9 : stripMat T9 = stripMat T ^ 9 := by
    rw [← (mul1 (C := T9) wf_T8 wf_T (by bm_strips4 CFSG.KC.BM.S31.c_T9 69)), e8, ← pow_succ]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ne1 wf_T neT, ?_⟩
  · have := one1 wf_T30 wf_T (by bm_strips4 CFSG.KC.BM.S31.c_T31 69)
    rwa [e30, ← pow_succ] at this
  · rw [← e9, (mul1 (C := PXT) wf_X wf_T (by bm_strips4 CFSG.KC.BM.S31.c_PXT 69)), (mul1 (C := PXT) wf_T9 wf_X (by bm_strips4 CFSG.KC.BM.S31.c_PXTb 69))]

open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def tB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 52
open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def xB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 201

theorem B31_data : orderOf tB = 31 ∧ xB * tB * xB⁻¹ = tB ^ 9 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vT : bMat tB = stripMat T := hR 0 (by norm_num)
  have vX : bMat xB = stripMat X := hR 1 (by norm_num)
  obtain ⟨hT, hTne, hXT⟩ := facts
  refine ⟨orderOf_of_bMat (by norm_num) (by rw [vT]; exact hT) (by rw [vT]; exact hTne), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact bMat_injective (by rw [map_mul, map_mul, map_pow, vT, vX]; exact hXT)

theorem B31_witness_ok : ∃ t x : CFSG.Blueprint.NativeSporadic.B, orderOf t = 31 ∧ x * t * x⁻¹ = t ^ 9 :=
  ⟨tB, xB, B31_data⟩

end CFSG.LeanEval.Ore.Slp31
