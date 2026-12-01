module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk10C
public import LeanEval.Ore.Sporadic.B.P7K.Rk10W

/-!
# P7K: class `10` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word10 : bMat (gword [9, 7, 9, 3, 1, 2]) = stripMat R10 := by
  have e := stripMat_mul_of_allStrips (Ws := [fi, u2i, SevenLocal.u1, SevenLocal.s4, SevenLocal.f]) (C := R10)
    (by simp [wf_fi, wf_u2i, wf_u1, wf_s4, wf_f]) wf_u2i (by bm_strips4 CFSG.KC.BM.P7R.cR10 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl1, bMat_gl2, bMat_gl3, bMat_gl7, bMat_gl9, Matrix.mul_assoc]

/-- the involution power of the word `[9, 7, 9, 3, 1, 2]` is a `2B` involution -/
theorem vac_word10 : BabyInv 1 (gword [9, 7, 9, 3, 1, 2] ^ (orderOf (gword [9, 7, 9, 3, 1, 2]) / 2)) := by
  refine babyInv_of_pow_rank _ 2 (stripMat T10) ?_ ?_ ?_
  · rw [show 2 ^ 2 = 2 * 2 from rfl, pow_mul, sq, sq, bMat_word10,
      stripMat_mul1 wf_R10 wf_R10 (by bm_strips4 CFSG.KC.BM.P7R.cS10 69)]
    exact stripMat_mul1 wf_S10 wf_S10 (by bm_strips4 CFSG.KC.BM.P7R.cT10 69)
  · exact stripMat_mul1_one wf_T10 wf_T10 (by bm_strips4 CFSG.KC.BM.P7R.cO10 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_T10 wf_Prk10 wf_Rrk10
      (by bm_stripsx CFSG.KC.BM.P7R.rk10_ 69) shape_rk10 ech_rk10

end CFSG.LeanEval.Ore.P7K
