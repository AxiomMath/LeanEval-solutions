module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Slp11A.Regs
public import LeanEval.Ore.Sporadic.B.Slp11A.FWf
public import LeanEval.Ore.Sporadic.B.Slp11A.FCheck0
public import LeanEval.Ore.Sporadic.B.Slp11A.FCheck1
public import LeanEval.Ore.Sporadic.B.Slp11A.FCheck2
public import LeanEval.Ore.Sporadic.B.Slp11A.FCheck3

public section

namespace CFSG.LeanEval.Ore.Slp11A

open CFSG.KC.BM CFSG.KC.BM.S11A CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts :
    stripMat Y ^ 11 = 1 ∧ stripMat Y ≠ 1 ∧
    stripMat X0 * stripMat X0 = 1 ∧ stripMat X1 * stripMat X1 = 1 ∧
    stripMat X2 * stripMat X2 = 1 ∧ stripMat X3 * stripMat X3 = 1 ∧
    stripMat X0 * stripMat X1 * stripMat X0 = stripMat X1 * stripMat X0 * stripMat X1 ∧
    stripMat X1 * stripMat X2 * stripMat X1 = stripMat X2 * stripMat X1 * stripMat X2 ∧
    stripMat X2 * stripMat X3 * stripMat X2 = stripMat X3 * stripMat X2 * stripMat X3 ∧
    stripMat X0 * stripMat X2 = stripMat X2 * stripMat X0 ∧
    stripMat X0 * stripMat X3 = stripMat X3 * stripMat X0 ∧
    stripMat X1 * stripMat X3 = stripMat X3 * stripMat X1 ∧
    stripMat X0 * stripMat Y = stripMat Y * stripMat X0 ∧
    stripMat X1 * stripMat Y = stripMat Y * stripMat X1 ∧
    stripMat X2 * stripMat Y = stripMat Y * stripMat X2 ∧
    stripMat X3 * stripMat Y = stripMat Y * stripMat X3 ∧
    stripMat X0 * stripMat X2 ≠ 1 ∧
    stripMat N * stripMat Y = stripMat Y ^ 2 * stripMat N ∧
    stripMat N * stripMat X0 = stripMat X0 * stripMat N ∧
    stripMat N * stripMat X1 = stripMat X1 * stripMat N ∧
    stripMat N * stripMat X2 = stripMat X2 * stripMat N ∧
    stripMat N * stripMat X3 = stripMat X3 * stripMat N ∧
    stripMat A2 * stripMat B2 = stripMat Y * (stripMat X0 * stripMat X1 * stripMat X2) * (stripMat B2 * stripMat A2) ∧
    stripMat A1 * stripMat B1 = stripMat Y * stripMat X0 * (stripMat B1 * stripMat A1) := by
  have e2 : stripMat Y2 = stripMat Y ^ 2 := by
    rw [← (mul1 wf_Y wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_Y2 69) : stripMat Y * stripMat Y = stripMat Y2), sq]
  have e4 : stripMat Y4 = stripMat Y ^ 4 := by
    rw [← (mul1 wf_Y2 wf_Y2 (by bm_strips4 CFSG.KC.BM.S11A.c_Y4 69) : stripMat Y2 * stripMat Y2 = stripMat Y4), e2, ← pow_add]
  have e8 : stripMat Y8 = stripMat Y ^ 8 := by
    rw [← (mul1 wf_Y4 wf_Y4 (by bm_strips4 CFSG.KC.BM.S11A.c_Y8 69) : stripMat Y4 * stripMat Y4 = stripMat Y8), e4, ← pow_add]
  have e10 : stripMat Y10 = stripMat Y ^ 10 := by
    rw [← (mul1 wf_Y8 wf_Y2 (by bm_strips4 CFSG.KC.BM.S11A.c_Y10 69) : stripMat Y8 * stripMat Y2 = stripMat Y10), e8, e2, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  have eP01 : stripMat X0 * stripMat X1 = stripMat P01 := (mul1 wf_X0 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_P01 69) : stripMat X0 * stripMat X1 = stripMat P01)
  have eZ2 : stripMat Z2 = stripMat X0 * stripMat X1 * stripMat X2 := by
    rw [← mul1 (C := Z2) wf_P01 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_Z2 69), eP01]
  have eW2 : stripMat W2 = stripMat Y * (stripMat X0 * stripMat X1 * stripMat X2) := by
    rw [← eZ2, ← mul1 (C := W2) wf_Y wf_Z2 (by bm_strips4 CFSG.KC.BM.S11A.c_W2 69)]
  have eW1 : stripMat W1 = stripMat Y * stripMat X0 := by
    rw [← mul1 (C := W1) wf_Y wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_W1 69)]
  refine ⟨?_, ne1 wf_Y neY, (one1 wf_X0 wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_sq0 69)), (one1 wf_X1 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_sq1 69)),
    (one1 wf_X2 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_sq2 69)), (one1 wf_X3 wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_sq3 69)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := one1 wf_Y10 wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_Y11 69)
    rwa [e10, ← pow_succ] at this
  · rw [(mul1 wf_X0 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_P01 69) : stripMat X0 * stripMat X1 = stripMat P01), (mul1 wf_P01 wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_Q01 69) : stripMat P01 * stripMat X0 = stripMat Q01),
      (mul1 wf_X1 wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_P10 69) : stripMat X1 * stripMat X0 = stripMat P10), (mul1 wf_P10 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_Q01b 69) : stripMat P10 * stripMat X1 = stripMat Q01)]
  · rw [(mul1 wf_X1 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_P12 69) : stripMat X1 * stripMat X2 = stripMat P12), (mul1 wf_P12 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_Q12 69) : stripMat P12 * stripMat X1 = stripMat Q12),
      (mul1 wf_X2 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_P21 69) : stripMat X2 * stripMat X1 = stripMat P21), (mul1 wf_P21 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_Q12b 69) : stripMat P21 * stripMat X2 = stripMat Q12)]
  · rw [(mul1 wf_X2 wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_P23 69) : stripMat X2 * stripMat X3 = stripMat P23), (mul1 wf_P23 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_Q23 69) : stripMat P23 * stripMat X2 = stripMat Q23),
      (mul1 wf_X3 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_P32 69) : stripMat X3 * stripMat X2 = stripMat P32), (mul1 wf_P32 wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_Q23b 69) : stripMat P32 * stripMat X3 = stripMat Q23)]
  · rw [(mul1 wf_X0 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_K02 69) : stripMat X0 * stripMat X2 = stripMat K02), (mul1 wf_X2 wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_K02b 69) : stripMat X2 * stripMat X0 = stripMat K02)]
  · rw [(mul1 wf_X0 wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_K03 69) : stripMat X0 * stripMat X3 = stripMat K03), (mul1 wf_X3 wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_K03b 69) : stripMat X3 * stripMat X0 = stripMat K03)]
  · rw [(mul1 wf_X1 wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_K13 69) : stripMat X1 * stripMat X3 = stripMat K13), (mul1 wf_X3 wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_K13b 69) : stripMat X3 * stripMat X1 = stripMat K13)]
  · rw [(mul1 wf_X0 wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_XY0 69) : stripMat X0 * stripMat Y = stripMat XY0), (mul1 wf_Y wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_XY0b 69) : stripMat Y * stripMat X0 = stripMat XY0)]
  · rw [(mul1 wf_X1 wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_XY1 69) : stripMat X1 * stripMat Y = stripMat XY1), (mul1 wf_Y wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_XY1b 69) : stripMat Y * stripMat X1 = stripMat XY1)]
  · rw [(mul1 wf_X2 wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_XY2 69) : stripMat X2 * stripMat Y = stripMat XY2), (mul1 wf_Y wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_XY2b 69) : stripMat Y * stripMat X2 = stripMat XY2)]
  · rw [(mul1 wf_X3 wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_XY3 69) : stripMat X3 * stripMat Y = stripMat XY3), (mul1 wf_Y wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_XY3b 69) : stripMat Y * stripMat X3 = stripMat XY3)]
  · rw [(mul1 wf_X0 wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_K02 69) : stripMat X0 * stripMat X2 = stripMat K02)]
    exact ne1 wf_K02 neK02
  · rw [← e2, (mul1 wf_N wf_Y (by bm_strips4 CFSG.KC.BM.S11A.c_NY 69) : stripMat N * stripMat Y = stripMat NY), (mul1 wf_Y2 wf_N (by bm_strips4 CFSG.KC.BM.S11A.c_NYb 69) : stripMat Y2 * stripMat N = stripMat NY)]
  · rw [(mul1 wf_N wf_X0 (by bm_strips4 CFSG.KC.BM.S11A.c_NX0 69) : stripMat N * stripMat X0 = stripMat NX0), (mul1 wf_X0 wf_N (by bm_strips4 CFSG.KC.BM.S11A.c_NX0b 69) : stripMat X0 * stripMat N = stripMat NX0)]
  · rw [(mul1 wf_N wf_X1 (by bm_strips4 CFSG.KC.BM.S11A.c_NX1 69) : stripMat N * stripMat X1 = stripMat NX1), (mul1 wf_X1 wf_N (by bm_strips4 CFSG.KC.BM.S11A.c_NX1b 69) : stripMat X1 * stripMat N = stripMat NX1)]
  · rw [(mul1 wf_N wf_X2 (by bm_strips4 CFSG.KC.BM.S11A.c_NX2 69) : stripMat N * stripMat X2 = stripMat NX2), (mul1 wf_X2 wf_N (by bm_strips4 CFSG.KC.BM.S11A.c_NX2b 69) : stripMat X2 * stripMat N = stripMat NX2)]
  · rw [(mul1 wf_N wf_X3 (by bm_strips4 CFSG.KC.BM.S11A.c_NX3 69) : stripMat N * stripMat X3 = stripMat NX3), (mul1 wf_X3 wf_N (by bm_strips4 CFSG.KC.BM.S11A.c_NX3b 69) : stripMat X3 * stripMat N = stripMat NX3)]
  · rw [← eW2, (mul1 wf_A2 wf_B2 (by bm_strips4 CFSG.KC.BM.S11A.c_C2 69) : stripMat A2 * stripMat B2 = stripMat C2), (mul1 wf_B2 wf_A2 (by bm_strips4 CFSG.KC.BM.S11A.c_F2 69) : stripMat B2 * stripMat A2 = stripMat F2)]
    exact (mul1 (C := C2) wf_W2 wf_F2 (by bm_strips4 CFSG.KC.BM.S11A.c_G2 69)).symm
  · rw [← eW1, (mul1 wf_A1 wf_B1 (by bm_strips4 CFSG.KC.BM.S11A.c_C1 69) : stripMat A1 * stripMat B1 = stripMat C1), (mul1 wf_B1 wf_A1 (by bm_strips4 CFSG.KC.BM.S11A.c_F1 69) : stripMat B1 * stripMat A1 = stripMat F1)]
    exact (mul1 (C := C1) wf_W1 wf_F1 (by bm_strips4 CFSG.KC.BM.S11A.c_G1 69)).symm

open CFSG.Monster.B.Primes.Native in
theorem witness_ok : ∃ y x0 x1 x2 x3 n a2 b2 a1 b1 : CFSG.Blueprint.NativeSporadic.B,
    y ^ 11 = 1 ∧ y ≠ 1 ∧ x0 * x0 = 1 ∧ x1 * x1 = 1 ∧ x2 * x2 = 1 ∧ x3 * x3 = 1 ∧
    x0 * x1 * x0 = x1 * x0 * x1 ∧ x1 * x2 * x1 = x2 * x1 * x2 ∧ x2 * x3 * x2 = x3 * x2 * x3 ∧
    x0 * x2 = x2 * x0 ∧ x0 * x3 = x3 * x0 ∧ x1 * x3 = x3 * x1 ∧
    x0 * y = y * x0 ∧ x1 * y = y * x1 ∧ x2 * y = y * x2 ∧ x3 * y = y * x3 ∧ x0 * x2 ≠ 1 ∧
    n * y * n⁻¹ = y ^ 2 ∧ n * x0 = x0 * n ∧ n * x1 = x1 * n ∧ n * x2 = x2 * n ∧ n * x3 = x3 * n ∧
    a2 * b2 = y * (x0 * x1 * x2) * (b2 * a2) ∧
    a1 * b1 = y * x0 * (b1 * a1) := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vY : bMat (runG prog bA₁ bA₂ 268) = stripMat Y := hR 0 (by norm_num)
  have v0 : bMat (runG prog bA₁ bA₂ 402) = stripMat X0 := hR 1 (by norm_num)
  have v1 : bMat (runG prog bA₁ bA₂ 525) = stripMat X1 := hR 2 (by norm_num)
  have v2 : bMat (runG prog bA₁ bA₂ 540) = stripMat X2 := hR 3 (by norm_num)
  have v3 : bMat (runG prog bA₁ bA₂ 427) = stripMat X3 := hR 4 (by norm_num)
  have vN : bMat (runG prog bA₁ bA₂ 776) = stripMat N := hR 5 (by norm_num)
  have va2 : bMat (runG prog bA₁ bA₂ 2072) = stripMat A2 := hR 6 (by norm_num)
  have vb2 : bMat (runG prog bA₁ bA₂ 2073) = stripMat B2 := hR 7 (by norm_num)
  have va1 : bMat (runG prog bA₁ bA₂ 2225) = stripMat A1 := hR 8 (by norm_num)
  have vb1 : bMat (runG prog bA₁ bA₂ 2226) = stripMat B1 := hR 9 (by norm_num)
  obtain ⟨hy, hyne, s0, s1, s2, s3, b0, b1, b2, c02, c03, c13, y0, y1, y2, y3, ne02, nn, n0, n1, n2, n3, cm2, cm1⟩ :=
    facts
  refine ⟨runG prog bA₁ bA₂ 268, runG prog bA₁ bA₂ 402, runG prog bA₁ bA₂ 525, runG prog bA₁ bA₂ 540, runG prog bA₁ bA₂ 427, runG prog bA₁ bA₂ 776, runG prog bA₁ bA₂ 2072, runG prog bA₁ bA₂ 2073, runG prog bA₁ bA₂ 2225, runG prog bA₁ bA₂ 2226, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pow_of_bMat (by rw [vY]; exact hy)
  · exact ne_one_of_bMat (by rw [vY]; exact hyne)
  · exact mul_self_of_bMat (by rw [v0]; exact s0)
  · exact mul_self_of_bMat (by rw [v1]; exact s1)
  · exact mul_self_of_bMat (by rw [v2]; exact s2)
  · exact mul_self_of_bMat (by rw [v3]; exact s3)
  · exact bMat_injective (by simp only [map_mul, v0, v1]; exact b0)
  · exact bMat_injective (by simp only [map_mul, v1, v2]; exact b1)
  · exact bMat_injective (by simp only [map_mul, v2, v3]; exact b2)
  · exact comm_of_bMat (by rw [v0, v2]; exact c02)
  · exact comm_of_bMat (by rw [v0, v3]; exact c03)
  · exact comm_of_bMat (by rw [v1, v3]; exact c13)
  · exact comm_of_bMat (by rw [v0, vY]; exact y0)
  · exact comm_of_bMat (by rw [v1, vY]; exact y1)
  · exact comm_of_bMat (by rw [v2, vY]; exact y2)
  · exact comm_of_bMat (by rw [v3, vY]; exact y3)
  · exact ne_one_of_bMat (by rw [map_mul, v0, v2]; exact ne02)
  · rw [mul_inv_eq_iff_eq_mul]
    exact bMat_injective (by rw [map_mul, map_mul, map_pow, vN, vY]; exact nn)
  · exact bMat_injective (by rw [map_mul, map_mul, vN, v0]; exact n0)
  · exact bMat_injective (by rw [map_mul, map_mul, vN, v1]; exact n1)
  · exact bMat_injective (by rw [map_mul, map_mul, vN, v2]; exact n2)
  · exact bMat_injective (by rw [map_mul, map_mul, vN, v3]; exact n3)
  · exact bMat_injective (by simp only [map_mul, vY, v0, v1, v2, va2, vb2]; exact cm2)
  · exact bMat_injective (by simp only [map_mul, vY, v0, v1, v2, va1, vb1]; exact cm1)


end CFSG.LeanEval.Ore.Slp11A
