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
public import LeanEval.Ore.Sporadic.B.P3A.SrG0C0
public import LeanEval.Ore.Sporadic.B.P3A.SrG0W

public section

namespace CFSG.LeanEval.Ore.P3AGR

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.KC.BM.P3AR CFSG.LeanEval.Ore.P3AG CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

@[expose] noncomputable def gC : CFSG.Blueprint.NativeSporadic.B := regS 110
@[expose] noncomputable def gD : CFSG.Blueprint.NativeSporadic.B := regS 161

theorem vC : bMat gC = stripMat v142 := regsPre_bMat.2.1
theorem vD : bMat gD = stripMat v168 := regsPre_bMat.2.2

theorem vCI : bMat gC⁻¹ = stripMat CI :=
  map_inv_eq_of_mul_eq_one bMat gC (by rw [vC]; exact one1 wf_v142 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_CI 69))
theorem vDI : bMat gD⁻¹ = stripMat DI :=
  map_inv_eq_of_mul_eq_one bMat gD (by rw [vD]; exact one1 wf_v168 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_DI 69))

@[expose] noncomputable def LCD : ℕ × Bool → Matrix (Fin 4370) (Fin 4370) (ZMod 2) := fun l =>
  if l.2 then (if l.1 = 0 then stripMat v142 else stripMat v168) else (if l.1 = 0 then stripMat CI else stripMat DI)

theorem hLCD : ∀ l : ℕ × Bool, bMat (if l.2 then img2 gC gD l.1 else (img2 gC gD l.1)⁻¹) = LCD l := by
  rintro ⟨i, s⟩
  by_cases hi : i = 0 <;> cases s <;> simp [LCD, img2, hi, vC, vD, vCI, vDI]

theorem wp_Bw : bMat (wordProd (img2 gC gD) gBw) = stripMat BW_13 := by
  refine wordProd_chain bMat (img2 gC gD) LCD hLCD gBw (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat BW_2 | 3 => stripMat BW_3 | 4 => stripMat BW_4 | 5 => stripMat BW_5 | 6 => stripMat BW_6 | 7 => stripMat BW_7 | 8 => stripMat BW_8 | 9 => stripMat BW_9 | 10 => stripMat BW_10 | 11 => stripMat BW_11 | 12 => stripMat BW_12 | 13 => stripMat BW_13 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 13 := by
    have : (gBw).length = 13 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_2 69)).symm
  · exact (mul1 wf_BW_2 wf_v168 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_3 69)).symm
  · exact (mul1 wf_BW_3 wf_v168 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_4 69)).symm
  · exact (mul1 wf_BW_4 wf_v168 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_5 69)).symm
  · exact (mul1 wf_BW_5 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_6 69)).symm
  · exact (mul1 wf_BW_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_7 69)).symm
  · exact (mul1 wf_BW_7 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_8 69)).symm
  · exact (mul1 wf_BW_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_9 69)).symm
  · exact (mul1 wf_BW_9 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_10 69)).symm
  · exact (mul1 wf_BW_10 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_11 69)).symm
  · exact (mul1 wf_BW_11 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_12 69)).symm
  · exact (mul1 wf_BW_12 wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_BW_13 69)).symm

@[expose] noncomputable def gB : CFSG.Blueprint.NativeSporadic.B := wordProd (img2 gC gD) gBw

theorem vB : bMat gB = stripMat BW_13 := wp_Bw
theorem vBI : bMat gB⁻¹ = stripMat BI :=
  map_inv_eq_of_mul_eq_one bMat gB (by rw [vB]; exact one1 wf_BW_13 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_BI 69))

@[expose] noncomputable def LCb : ℕ × Bool → Matrix (Fin 4370) (Fin 4370) (ZMod 2) := fun l =>
  if l.2 then (if l.1 = 0 then stripMat v142 else stripMat BW_13) else (if l.1 = 0 then stripMat CI else stripMat BI)

theorem hLCb : ∀ l : ℕ × Bool, bMat (if l.2 then img2 gC gB l.1 else (img2 gC gB l.1)⁻¹) = LCb l := by
  rintro ⟨i, s⟩
  by_cases hi : i = 0 <;> cases s <;> simp [LCb, img2, hi, vC, vB, vCI, vBI]

end CFSG.LeanEval.Ore.P3AGR
