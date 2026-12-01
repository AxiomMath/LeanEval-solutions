module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Slp47.Regs
public import LeanEval.Ore.Sporadic.B.Slp47.FCheck
public import LeanEval.Ore.Sporadic.B.Slp47.FWf

public section

namespace CFSG.LeanEval.Ore.Slp47

open CFSG.KC.BM CFSG.KC.BM.S47 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem s47_facts : stripMat T47 ^ 47 = 1 ∧ stripMat T47 ≠ 1 ∧
    stripMat X47 * stripMat T47 = stripMat T47 ^ 2 * stripMat X47 := by
  have e2 : stripMat T2 = stripMat T47 ^ 2 := by
    rw [← mul1 wf_T47 wf_T47 (by bm_strips4 CFSG.KC.BM.S47.c_T2 69), sq]
  have e4 : stripMat T4 = stripMat T47 ^ 4 := by
    rw [← mul1 wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S47.c_T4 69), e2, ← pow_add]
  have e8 : stripMat T8 = stripMat T47 ^ 8 := by
    rw [← mul1 wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S47.c_T8 69), e4, ← pow_add]
  have e16 : stripMat T16 = stripMat T47 ^ 16 := by
    rw [← mul1 wf_T8 wf_T8 (by bm_strips4 CFSG.KC.BM.S47.c_T16 69), e8, ← pow_add]
  have e32 : stripMat T32 = stripMat T47 ^ 32 := by
    rw [← mul1 wf_T16 wf_T16 (by bm_strips4 CFSG.KC.BM.S47.c_T32 69), e16, ← pow_add]
  have e40 : stripMat T40 = stripMat T47 ^ 40 := by
    rw [← mul1 wf_T32 wf_T8 (by bm_strips4 CFSG.KC.BM.S47.c_T40 69), e32, e8, ← pow_add]
  have e44 : stripMat T44 = stripMat T47 ^ 44 := by
    rw [← mul1 wf_T40 wf_T4 (by bm_strips4 CFSG.KC.BM.S47.c_T44 69), e40, e4, ← pow_add]
  have e46 : stripMat T46 = stripMat T47 ^ 46 := by
    rw [← mul1 wf_T44 wf_T2 (by bm_strips4 CFSG.KC.BM.S47.c_T46 69), e44, e2, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · have := one1 wf_T46 wf_T47 (by bm_strips4 CFSG.KC.BM.S47.c_T47one 69)
    rwa [e46, ← pow_succ] at this
  · exact stripMat_ne_one_of_strip wf_T47 (j := 0) (by norm_num) neT47
  · rw [← e2, mul1 (C := Pxt) wf_X47 wf_T47 (by bm_strips4 CFSG.KC.BM.S47.c_Pxt 69),
      mul1 (C := Pxt) wf_T2 wf_X47 (by bm_strips4 CFSG.KC.BM.S47.c_Pxt2 69)]

open CFSG.Monster.B.Primes.Native in
theorem B47_witness_ok : ∃ t x : CFSG.Blueprint.NativeSporadic.B,
    orderOf t = 47 ∧ x * t * x⁻¹ = t ^ 2 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have hT : bMat (runG prog bA₁ bA₂ 1) = stripMat T47 := hR 0 (by norm_num)
  have hX : bMat (runG prog bA₁ bA₂ 3) = stripMat X47 := hR 1 (by norm_num)
  obtain ⟨h47, hne, hcomm⟩ := s47_facts
  refine ⟨runG prog bA₁ bA₂ 1, runG prog bA₁ bA₂ 3, ?_, ?_⟩
  · exact orderOf_of_bMat (by norm_num) (by rw [hT]; exact h47) (by rw [hT]; exact hne)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, hT, hX]; exact hcomm)

end CFSG.LeanEval.Ore.Slp47
