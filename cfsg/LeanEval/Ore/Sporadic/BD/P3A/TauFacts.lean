module

public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TauReg
public import LeanEval.Ore.Sporadic.B.P3A.TauD
public import LeanEval.Ore.Sporadic.B.P3A.TauW
public import LeanEval.Ore.Sporadic.B.P3A.TauC
public import LeanEval.Ore.Sporadic.B.P3A.TauRankChk
public import Certificates.Kernel.BabyMonster.FiveA.RankLin
public import Certificates.Kernel.BabyMonster.ChainN

/-!
# Facts about `τ = reg 34`

`regS 34 = v50` (obtained from the first 32 instructions of `prog`, `B/P3A/TauReg.lean`) is an
involution inverting `s0 = regS 37`, commuting with `regS 110`, `regS 161`, and `rank (τ - 1) = 1860`.
It was found by `tools/bm` (`bm prog … 190` with a test for registers that invert `s0`).
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned
  CFSG.Monster.B.Primes.Native CertificateChecks.KernelBM.FiveA

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem prog_eq_tau : prog = progTau ++ prog.drop 32 := by
  have : prog.take 32 = progTau := rfl
  rw [← this]; exact (List.take_append_drop 32 prog).symm

theorem regS_34_bMat : bMat (regS 34) = stripMat v50 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTau_ok
  have h34 : ∀ i ∈ prog.drop 32, insOut i ≠ 34 := by decide +kernel
  have e : runG prog bA₁ bA₂ 34 = runG progTau bA₁ bA₂ 34 := by
    conv_lhs => rw [prog_eq_tau]
    unfold runG
    rw [List.foldl_append, foldl_insStepG_of_ne 34 _ _ h34]
  unfold regS; rw [e]; exact hR 0 (by norm_num)

theorem rank_tau : (stripMat v50 - 1).rank = 1860 :=
  rank_sub_one_of_cert (by norm_num) wf_v50 wf_PrkTau wf_RrkTau
    (by bm_stripsx CFSG.KC.BM.P3A.rkTau_ 69) shape_rkTau ech_rkTau

theorem regS_34_rank : Matrix.rank ((regS 34).val.val - 1) = 1860 := by
  change Matrix.rank (bMat (regS 34) - 1) = _
  rw [regS_34_bMat]; exact rank_tau

/-- `τ = reg 34` is an involution inverting `s0` and commuting with `C = reg 110`, `D = reg 161`. -/
theorem tau_facts : regS 34 * regS 34 = 1 ∧ regS 34 * regS 37 = regS 37 ^ 2 * regS 34 ∧
    regS 110 * regS 34 = regS 34 * regS 110 ∧ regS 161 * regS 34 = regS 34 * regS 161 := by
  obtain ⟨v_S0, v_C, v_D⟩ := regsPre_bMat
  have v_T := regS_34_bMat
  have e2 : stripMat S0S0 = stripMat S0 ^ 2 := by
    rw [← mul1 (C := S0S0) wf_S0 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_S0S0 69), sq]
  refine ⟨bMat_injective ?_, bMat_injective ?_, bMat_injective ?_, bMat_injective ?_⟩
  · rw [map_mul, map_one, v_T]
    exact one1 wf_v50 wf_v50 (by bm_strips4 CFSG.KC.BM.P3A.c_TauSq 69)
  · rw [map_mul, map_mul, map_pow, v_T, v_S0, ← e2,
      mul1 (C := TauS0) wf_v50 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_TauS0a 69),
      mul1 (C := TauS0) wf_S0S0 wf_v50 (by bm_strips4 CFSG.KC.BM.P3A.c_TauS0b 69)]
  · rw [map_mul, map_mul, v_T, v_C,
      mul1 (C := TauC) wf_v142 wf_v50 (by bm_strips4 CFSG.KC.BM.P3A.c_TauCb 69),
      mul1 (C := TauC) wf_v50 wf_v142 (by bm_strips4 CFSG.KC.BM.P3A.c_TauCa 69)]
  · rw [map_mul, map_mul, v_T, v_D,
      mul1 (C := TauD) wf_v168 wf_v50 (by bm_strips4 CFSG.KC.BM.P3A.c_TauDb 69),
      mul1 (C := TauD) wf_v50 wf_v168 (by bm_strips4 CFSG.KC.BM.P3A.c_TauDa 69)]

end CFSG.LeanEval.Ore.P3A
