module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk6C
public import LeanEval.Ore.Sporadic.B.P7K.Rk6W

/-!
# P7K: class `6` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word6 : bMat (gword [2, 1, 8, 2, 0, 7, 3]) = stripMat R6 := by
  have e := stripMat_mul_of_allStrips (Ws := [SevenLocal.s4, u1i, SevenLocal.f, SevenLocal.s3, fi, SevenLocal.u1]) (C := R6)
    (by simp [wf_s4, wf_u1i, wf_f, wf_s3, wf_fi, wf_u1]) wf_f (by bm_strips4 CFSG.KC.BM.P7R.cR6 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl0, bMat_gl1, bMat_gl2, bMat_gl3, bMat_gl7, bMat_gl8, Matrix.mul_assoc]

/-- the involution power of the word `[2, 1, 8, 2, 0, 7, 3]` is a `2B` involution -/
theorem vac_word6 : BabyInv 1 (gword [2, 1, 8, 2, 0, 7, 3] ^ (orderOf (gword [2, 1, 8, 2, 0, 7, 3]) / 2)) := by
  refine babyInv_of_pow_rank _ 1 (stripMat S6) ?_ ?_ ?_
  · rw [pow_one, sq, bMat_word6]
    exact stripMat_mul1 wf_R6 wf_R6 (by bm_strips4 CFSG.KC.BM.P7R.cS6 69)
  · exact stripMat_mul1_one wf_S6 wf_S6 (by bm_strips4 CFSG.KC.BM.P7R.cO6 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_S6 wf_Prk6 wf_Rrk6
      (by bm_stripsx CFSG.KC.BM.P7R.rk6_ 69) shape_rk6 ech_rk6

end CFSG.LeanEval.Ore.P7K
