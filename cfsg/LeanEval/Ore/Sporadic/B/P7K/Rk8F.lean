module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk8C
public import LeanEval.Ore.Sporadic.B.P7K.Rk8W

/-!
# P7K: class `8` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word8 : bMat (gword [9, 7, 4, 2, 4, 2, 0]) = stripMat R8 := by
  have e := stripMat_mul_of_allStrips (Ws := [fi, SevenLocal.u2, SevenLocal.f, SevenLocal.u2, SevenLocal.f, SevenLocal.s3]) (C := R8)
    (by simp [wf_fi, wf_u2, wf_f, wf_u2, wf_f, wf_s3]) wf_u2i (by bm_strips4 CFSG.KC.BM.P7R.cR8 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl0, bMat_gl2, bMat_gl4, bMat_gl7, bMat_gl9, Matrix.mul_assoc]

/-- the involution power of the word `[9, 7, 4, 2, 4, 2, 0]` is a `2B` involution -/
theorem vac_word8 : BabyInv 1 (gword [9, 7, 4, 2, 4, 2, 0] ^ (orderOf (gword [9, 7, 4, 2, 4, 2, 0]) / 2)) := by
  refine babyInv_of_pow_rank _ 1 (stripMat S8) ?_ ?_ ?_
  · rw [pow_one, sq, bMat_word8]
    exact stripMat_mul1 wf_R8 wf_R8 (by bm_strips4 CFSG.KC.BM.P7R.cS8 69)
  · exact stripMat_mul1_one wf_S8 wf_S8 (by bm_strips4 CFSG.KC.BM.P7R.cO8 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_S8 wf_Prk8 wf_Rrk8
      (by bm_stripsx CFSG.KC.BM.P7R.rk8_ 69) shape_rk8 ech_rk8

end CFSG.LeanEval.Ore.P7K
