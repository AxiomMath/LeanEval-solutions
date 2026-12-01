module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk5C
public import LeanEval.Ore.Sporadic.B.P7K.Rk5W

/-!
# P7K: class `5` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word5 : bMat (gword [4, 7, 9, 7, 8, 4]) = stripMat R5 := by
  have e := stripMat_mul_of_allStrips (Ws := [fi, u2i, fi, u1i, SevenLocal.u2]) (C := R5)
    (by simp [wf_fi, wf_u2i, wf_fi, wf_u1i, wf_u2]) wf_u2 (by bm_strips4 CFSG.KC.BM.P7R.cR5 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl4, bMat_gl7, bMat_gl8, bMat_gl9, Matrix.mul_assoc]

/-- the involution power of the word `[4, 7, 9, 7, 8, 4]` is a `2B` involution -/
theorem vac_word5 : BabyInv 1 (gword [4, 7, 9, 7, 8, 4] ^ (orderOf (gword [4, 7, 9, 7, 8, 4]) / 2)) := by
  refine babyInv_of_pow_rank _ 1 (stripMat S5) ?_ ?_ ?_
  · rw [pow_one, sq, bMat_word5]
    exact stripMat_mul1 wf_R5 wf_R5 (by bm_strips4 CFSG.KC.BM.P7R.cS5 69)
  · exact stripMat_mul1_one wf_S5 wf_S5 (by bm_strips4 CFSG.KC.BM.P7R.cO5 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_S5 wf_Prk5 wf_Rrk5
      (by bm_stripsx CFSG.KC.BM.P7R.rk5_ 69) shape_rk5 ech_rk5

end CFSG.LeanEval.Ore.P7K
