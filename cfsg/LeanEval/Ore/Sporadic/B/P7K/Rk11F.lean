module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk11C
public import LeanEval.Ore.Sporadic.B.P7K.Rk11W

/-!
# P7K: class `11` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word11 : bMat (gword [9, 3, 7, 0, 9]) = stripMat R11 := by
  have e := stripMat_mul_of_allStrips (Ws := [SevenLocal.u1, fi, SevenLocal.s3, u2i]) (C := R11)
    (by simp [wf_u1, wf_fi, wf_s3, wf_u2i]) wf_u2i (by bm_strips4 CFSG.KC.BM.P7R.cR11 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl0, bMat_gl3, bMat_gl7, bMat_gl9, Matrix.mul_assoc]

/-- the involution power of the word `[9, 3, 7, 0, 9]` is a `2B` involution -/
theorem vac_word11 : BabyInv 1 (gword [9, 3, 7, 0, 9] ^ (orderOf (gword [9, 3, 7, 0, 9]) / 2)) := by
  refine babyInv_of_pow_rank _ 2 (stripMat T11) ?_ ?_ ?_
  · rw [show 2 ^ 2 = 2 * 2 from rfl, pow_mul, sq, sq, bMat_word11,
      stripMat_mul1 wf_R11 wf_R11 (by bm_strips4 CFSG.KC.BM.P7R.cS11 69)]
    exact stripMat_mul1 wf_S11 wf_S11 (by bm_strips4 CFSG.KC.BM.P7R.cT11 69)
  · exact stripMat_mul1_one wf_T11 wf_T11 (by bm_strips4 CFSG.KC.BM.P7R.cO11 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_T11 wf_Prk11 wf_Rrk11
      (by bm_stripsx CFSG.KC.BM.P7R.rk11_ 69) shape_rk11 ech_rk11

end CFSG.LeanEval.Ore.P7K
