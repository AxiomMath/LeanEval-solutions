module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.Slp23.Regs
public import LeanEval.Ore.Sporadic.B.Slp23.FWf
public import LeanEval.Ore.Sporadic.B.Slp23.FCheck

public section

namespace CFSG.LeanEval.Ore.Slp23

open CFSG.KC.BM CFSG.KC.BM.S23 CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat T ^ 23 = 1 ∧ stripMat T ≠ 1 ∧ stripMat X * stripMat T = stripMat T ^ 2 * stripMat X ∧
    stripMat Z * stripMat Z = 1 ∧ stripMat Z ≠ 1 ∧ stripMat Z * stripMat T = stripMat T * stripMat Z ∧
    stripMat X * stripMat Z = stripMat Z * stripMat X ∧
    stripMat A * stripMat B = stripMat B * stripMat A * (stripMat T * stripMat Z) := by
  have e2 : stripMat T2 = stripMat T ^ 2 := by
    rw [← (mul1 (C := T2) wf_T wf_T (by bm_strips4 CFSG.KC.BM.S23.c_T2 69)), sq]
  have e4 : stripMat T4 = stripMat T ^ 4 := by
    rw [← (mul1 (C := T4) wf_T2 wf_T2 (by bm_strips4 CFSG.KC.BM.S23.c_T4 69)), e2, ← pow_add]
  have e8 : stripMat T8 = stripMat T ^ 8 := by
    rw [← (mul1 (C := T8) wf_T4 wf_T4 (by bm_strips4 CFSG.KC.BM.S23.c_T8 69)), e4, ← pow_add]
  have e16 : stripMat T16 = stripMat T ^ 16 := by
    rw [← (mul1 (C := T16) wf_T8 wf_T8 (by bm_strips4 CFSG.KC.BM.S23.c_T16 69)), e8, ← pow_add]
  have e20 : stripMat T20 = stripMat T ^ 20 := by
    rw [← (mul1 (C := T20) wf_T16 wf_T4 (by bm_strips4 CFSG.KC.BM.S23.c_T20 69)), e16, e4, ← pow_add]
  have e22 : stripMat T22 = stripMat T ^ 22 := by
    rw [← (mul1 (C := T22) wf_T20 wf_T2 (by bm_strips4 CFSG.KC.BM.S23.c_T22 69)), e20, e2, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ne1 wf_T neT, ?_, one1 wf_Z wf_Z (by bm_strips4 CFSG.KC.BM.S23.c_zz 69), ne1 wf_Z neZ, ?_, ?_, ?_⟩
  · have := one1 wf_T22 wf_T (by bm_strips4 CFSG.KC.BM.S23.c_T23 69)
    rwa [e22, ← pow_succ] at this
  · rw [← e2, (mul1 (C := PXT) wf_X wf_T (by bm_strips4 CFSG.KC.BM.S23.c_PXT 69)), (mul1 (C := PXT) wf_T2 wf_X (by bm_strips4 CFSG.KC.BM.S23.c_PXTb 69))]
  · rw [(mul1 (C := K) wf_Z wf_T (by bm_strips4 CFSG.KC.BM.S23.c_K 69)), (mul1 (C := K) wf_T wf_Z (by bm_strips4 CFSG.KC.BM.S23.c_Kb 69))]
  · rw [(mul1 (C := L) wf_X wf_Z (by bm_strips4 CFSG.KC.BM.S23.c_L 69)), (mul1 (C := L) wf_Z wf_X (by bm_strips4 CFSG.KC.BM.S23.c_Lb 69))]
  · rw [(mul1 (C := CAB) wf_A wf_B (by bm_strips4 CFSG.KC.BM.S23.c_CAB 69)), (mul1 (C := FBA) wf_B wf_A (by bm_strips4 CFSG.KC.BM.S23.c_FBA 69)), (mul1 (C := K) wf_T wf_Z (by bm_strips4 CFSG.KC.BM.S23.c_Kb 69))]
    exact ((mul1 (C := CAB) wf_FBA wf_K (by bm_strips4 CFSG.KC.BM.S23.c_G 69))).symm

open CFSG.Monster.B.Primes.Native in
theorem B23_data_ok : ∃ t x z : CFSG.Blueprint.NativeSporadic.B, orderOf t = 23 ∧ x * t * x⁻¹ = t ^ 2 ∧
    z * z = 1 ∧ z ≠ 1 ∧ z * t = t * z ∧ x * z = z * x ∧ t * z ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vT : bMat (runG prog bA₁ bA₂ 149) = stripMat T := hR 0 (by norm_num)
  have vX : bMat (runG prog bA₁ bA₂ 739) = stripMat X := hR 1 (by norm_num)
  have vZ : bMat (runG prog bA₁ bA₂ 247) = stripMat Z := hR 2 (by norm_num)
  have vA : bMat (runG prog bA₁ bA₂ 1000) = stripMat A := hR 3 (by norm_num)
  have vB : bMat (runG prog bA₁ bA₂ 1003) = stripMat B := hR 4 (by norm_num)
  obtain ⟨hT, hTne, hXT, hZZ, hZne, hZT, hXZ, hAB⟩ := facts
  refine ⟨runG prog bA₁ bA₂ 149, runG prog bA₁ bA₂ 739, runG prog bA₁ bA₂ 247, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orderOf_of_bMat (by norm_num) (by rw [vT]; exact hT) (by rw [vT]; exact hTne)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, vT, vX]; exact hXT)
  · exact mul_self_of_bMat (by rw [vZ]; exact hZZ)
  · exact ne_one_of_bMat (by rw [vZ]; exact hZne)
  · exact comm_of_bMat (by rw [vZ, vT]; exact hZT)
  · exact comm_of_bMat (by rw [vX, vZ]; exact hXZ)
  · refine mem_commutatorSet_of_mul_eq_inv (a := runG prog bA₁ bA₂ 1000) (b := runG prog bA₁ bA₂ 1003) ?_
    exact bMat_injective (by simp only [map_mul, vA, vB, vT, vZ]; exact hAB)

end CFSG.LeanEval.Ore.Slp23
