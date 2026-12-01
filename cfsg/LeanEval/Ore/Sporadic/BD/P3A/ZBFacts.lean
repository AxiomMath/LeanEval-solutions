module

public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.BD.ZBClass
public import LeanEval.Ore.Sporadic.B.P3A.ZBReg
public import LeanEval.Ore.Sporadic.B.P3A.ZBSq
public import LeanEval.Ore.Sporadic.B.P3A.ZBRankChk
public import Certificates.Kernel.BabyMonster.FiveA.RankLin
public import Certificates.Kernel.BabyMonster.ChainN

/-!
# `reg 1125` (the matrix `ZB`) is a 2B involution

`regS 1125 = ZB` has order `2` and `rank (ZB - 1) = 2048`, hence `BabyInv 1` and so it is
conjugate to `Local.BA.zB`.  The register is obtained from the last six instructions of `prog`
(`B/P3A/ZBReg.lean`); the rank is certified by `B/P3A/ZBRank*.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned
  CFSG.Monster.B.Primes.Native CertificateChecks.KernelBM.FiveA

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- the instructions `992..997` of `prog` are `progZB` -/
theorem prog_eq_zb :
    prog = prog.take 992 ++ progZB ++ (prog.drop 992).drop 6 := by
  have h : (prog.drop 992).take 6 = progZB := by with_unfolding_all rfl
  rw [List.append_assoc, ← h]
  conv_lhs => rw [← List.take_append_drop 992 prog, ← List.take_append_drop 6 (prog.drop 992)]

theorem runG_1125 :
    runG prog bA₁ bA₂ 1125 = runG progZB bA₁ bA₂ 1125 := by
  have h1 : ∀ i ∈ prog.take 992, insOut i ≠ 1 := by decide +kernel
  have h2 : ∀ i ∈ prog.take 992, insOut i ≠ 2 := by decide +kernel
  have h3 : ∀ i ∈ (prog.drop 992).drop 6, insOut i ≠ 1125 := by decide +kernel
  have e1 := foldl_insStepG_of_ne 1 (prog.take 992) (progInit bA₁ bA₂) h1
  have e2 := foldl_insStepG_of_ne 2 (prog.take 992) (progInit bA₁ bA₂) h2
  conv_lhs => rw [prog_eq_zb]
  unfold runG
  rw [List.foldl_append, foldl_insStepG_of_ne 1125 _ _ h3, List.foldl_append]
  generalize (prog.take 992).foldl insStepG (progInit bA₁ bA₂) = r at e1 e2
  have a1 : progInit bA₁ bA₂ 1 = bA₁ := by simp [progInit]
  have a2 : progInit bA₁ bA₂ 2 = bA₂ := by simp [progInit]
  rw [a1] at e1
  rw [a2] at e2
  simp [progZB, List.foldl, insStepG, Function.update, e1, e2, progInit]

theorem regS_1125_bMat : bMat (regS 1125) = stripMat ZB := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsZB_ok
  unfold regS
  rw [runG_1125]
  exact hR 0 (by norm_num)

theorem rank_ZB : (stripMat ZB - 1).rank = 2048 :=
  rank_sub_one_of_cert (by norm_num) wf_ZB wf_PrkZB wf_RrkZB
    (by bm_stripsx CFSG.KC.BM.P3A.rkZB_ 69) shape_rkZB ech_rkZB

theorem regS_1125_rank : Matrix.rank ((regS 1125).val.val - 1) = 2048 := by
  change Matrix.rank (bMat (regS 1125) - 1) = _
  rw [regS_1125_bMat]; exact rank_ZB

theorem regS_1125_sq : regS 1125 ^ 2 = 1 := by
  refine bMat_injective ?_
  rw [map_pow, map_one, regS_1125_bMat, sq]
  exact one1 wf_ZB wf_ZB (by bm_strips4 CFSG.KC.BM.P3A.ord_ZB 69)

theorem regS_1125_ne_one : regS 1125 ≠ 1 := by
  intro h
  have := regS_1125_rank
  rw [h] at this
  simp at this

theorem orderOf_regS_1125 : orderOf (regS 1125) = 2 :=
  orderOf_eq_prime regS_1125_sq regS_1125_ne_one

/-- **`reg 1125` (the matrix `ZB`) is conjugate to `Local.BA.zB`** (class 2B). -/
theorem reg1125_isConj_zB :
    IsConj (regS 1125) CFSG.LeanEval.Ore.Sporadic.Local.BA.zB :=
  CFSG.LeanEval.Ore.BD.isConj_zB_of_babyInv_one
    (CFSG.Monster.Existence.babyInv_one_of_rank_2048 orderOf_regS_1125 regS_1125_rank)

end CFSG.LeanEval.Ore.P3A
