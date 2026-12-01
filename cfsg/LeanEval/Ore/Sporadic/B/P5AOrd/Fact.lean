module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P5AOrd.Regs
public import LeanEval.Ore.Sporadic.B.P5AOrd.Wf
public import LeanEval.Ore.Sporadic.B.P5AOrd.FWf
public import LeanEval.Ore.Sporadic.B.P5AOrd.FCheck

public section

namespace CFSG.LeanEval.Ore.P5AOrd

open CFSG.KC.BM CFSG.KC.BM.P5AOrd CFSG.Monster.B CFSG.Monster.B.Pinned

set_option maxRecDepth 100000

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem facts : stripMat G2 ^ 70 = 1 ∧ stripMat G2 ^ 35 ≠ 1 ∧ stripMat G2 ^ 10 ≠ 1 := by
  obtain ⟨X, hX⟩ : ∃ X, X = stripMat G2 := ⟨_, rfl⟩
  rw [← hX]
  have e_G2 : stripMat G2 = X ^ 1 := by rw [pow_one, hX]
  have e_v10 : stripMat v10 = X ^ 2 := by
    rw [← (mul1 (C := v10) wf_G2 wf_G2 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v10 69))]; simp only [e_G2, e_G2, ← pow_add]
  have e_v11 : stripMat v11 = X ^ 4 := by
    rw [← (mul1 (C := v11) wf_v10 wf_v10 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v11 69))]; simp only [e_v10, e_v10, ← pow_add]
  have e_v12 : stripMat v12 = X ^ 8 := by
    rw [← (mul1 (C := v12) wf_v11 wf_v11 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v12 69))]; simp only [e_v11, e_v11, ← pow_add]
  have e_v13 : stripMat v13 = X ^ 6 := by
    rw [← (mul1 (C := v13) wf_v10 wf_v11 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v13 69))]; simp only [e_v10, e_v11, ← pow_add]
  have e_v14 : stripMat v14 = X ^ 14 := by
    rw [← (mul1 (C := v14) wf_v13 wf_v12 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v14 69))]; simp only [e_v13, e_v12, ← pow_add]
  have e_P5 : stripMat P5 = X ^ 5 := by
    rw [← (mul1 (C := P5) wf_G2 wf_v11 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_P5 69))]; simp only [e_G2, e_v11, ← pow_add]
  have e_P10 : stripMat P10 = X ^ 10 := by
    rw [← (mul1 (C := P10) wf_v10 wf_v12 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_P10 69))]; simp only [e_v10, e_v12, ← pow_add]
  have e_v52 : stripMat v52 = X ^ 16 := by
    rw [← (mul1 (C := v52) wf_v12 wf_v12 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v52 69))]; simp only [e_v12, e_v12, ← pow_add]
  have e_v53 : stripMat v53 = X ^ 32 := by
    rw [← (mul1 (C := v53) wf_v52 wf_v52 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v53 69))]; simp only [e_v52, e_v52, ← pow_add]
  have e_v54 : stripMat v54 = X ^ 3 := by
    rw [← (mul1 (C := v54) wf_G2 wf_v10 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v54 69))]; simp only [e_G2, e_v10, ← pow_add]
  have e_P35 : stripMat P35 = X ^ 35 := by
    rw [← (mul1 (C := P35) wf_v54 wf_v53 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_P35 69))]; simp only [e_v54, e_v53, ← pow_add]
  have e_v56 : stripMat v56 = X ^ 64 := by
    rw [← (mul1 (C := v56) wf_v53 wf_v53 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_v56 69))]; simp only [e_v53, e_v53, ← pow_add]
  have e_P70 : stripMat P70 = X ^ 70 := by
    rw [← (mul1 (C := P70) wf_v13 wf_v56 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_P70 69))]; simp only [e_v13, e_v56, ← pow_add]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨?_, ?_, ?_⟩
  · have := one1 wf_P35 wf_P35 (by bm_strips4 CFSG.KC.BM.P5AOrd.c_one35 69)
    rwa [e_P35, ← pow_add] at this
  · rw [← e_P35]; exact ne1 wf_P35 neP35
  · rw [← e_P10]; exact ne1 wf_P10 neP10

end CFSG.LeanEval.Ore.P5AOrd
