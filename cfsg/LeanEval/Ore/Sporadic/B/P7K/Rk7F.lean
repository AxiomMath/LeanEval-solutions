module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk7C
public import LeanEval.Ore.Sporadic.B.P7K.Rk7W

/-!
# P7K: class `7` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word7 : bMat (gword [0, 7, 4, 7, 4, 2]) = stripMat R7 := by
  have e := stripMat_mul_of_allStrips (Ws := [fi, SevenLocal.u2, fi, SevenLocal.u2, SevenLocal.f]) (C := R7)
    (by simp [wf_fi, wf_u2, wf_fi, wf_u2, wf_f]) wf_s3 (by bm_strips4 CFSG.KC.BM.P7R.cR7 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl0, bMat_gl2, bMat_gl4, bMat_gl7, Matrix.mul_assoc]

/-- the involution power of the word `[0, 7, 4, 7, 4, 2]` is a `2B` involution -/
theorem vac_word7 : BabyInv 1 (gword [0, 7, 4, 7, 4, 2] ^ (orderOf (gword [0, 7, 4, 7, 4, 2]) / 2)) := by
  refine babyInv_of_pow_rank _ 1 (stripMat S7) ?_ ?_ ?_
  · rw [pow_one, sq, bMat_word7]
    exact stripMat_mul1 wf_R7 wf_R7 (by bm_strips4 CFSG.KC.BM.P7R.cS7 69)
  · exact stripMat_mul1_one wf_S7 wf_S7 (by bm_strips4 CFSG.KC.BM.P7R.cO7 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_S7 wf_Prk7 wf_Rrk7
      (by bm_stripsx CFSG.KC.BM.P7R.rk7_ 69) shape_rk7 ech_rk7

end CFSG.LeanEval.Ore.P7K
