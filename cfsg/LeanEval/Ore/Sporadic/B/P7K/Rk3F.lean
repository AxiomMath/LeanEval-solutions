module

public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import LeanEval.Ore.Sporadic.B.P7K.Rk3C
public import LeanEval.Ore.Sporadic.B.P7K.Rk3W

/-!
# P7K: class `3` of 2-elements of `K` has `2B` involution power
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.KC.BM CFSG.KC.BM.P7R

theorem bMat_word3 : bMat (gword [9, 3, 1, 8, 2, 8, 1]) = stripMat R3 := by
  have e := stripMat_mul_of_allStrips (Ws := [SevenLocal.u1, SevenLocal.s4, u1i, SevenLocal.f, u1i, SevenLocal.s4]) (C := R3)
    (by simp [wf_u1, wf_s4, wf_u1i, wf_f, wf_u1i, wf_s4]) wf_u2i (by bm_strips4 CFSG.KC.BM.P7R.cR3 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl1, bMat_gl2, bMat_gl3, bMat_gl8, bMat_gl9, Matrix.mul_assoc]

/-- the involution power of the word `[9, 3, 1, 8, 2, 8, 1]` is a `2B` involution -/
theorem vac_word3 : BabyInv 1 (gword [9, 3, 1, 8, 2, 8, 1] ^ (orderOf (gword [9, 3, 1, 8, 2, 8, 1]) / 2)) := by
  refine babyInv_of_pow_rank _ 0 (stripMat R3) ?_ ?_ ?_
  · rw [pow_zero, pow_one]; exact bMat_word3
  · exact stripMat_mul1_one wf_R3 wf_R3 (by bm_strips4 CFSG.KC.BM.P7R.cO3 69)
  · exact CertificateChecks.KernelBM.FiveA.rank_sub_one_of_cert (by norm_num) wf_R3 wf_Prk3 wf_Rrk3
      (by bm_stripsx CFSG.KC.BM.P7R.rk3_ 69) shape_rk3 ech_rk3

end CFSG.LeanEval.Ore.P7K
