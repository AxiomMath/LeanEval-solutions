module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P7W2.Regs
public import LeanEval.Ore.Sporadic.B.P7T.Init
public import LeanEval.Ore.Sporadic.B.P7K.RkInvF
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenElems

/-!
# Commutator witness for the class `2` of `K`

`X * C = C * X * gword [7, 7, 8, 7, 3, 2, 3, 0]` and `X * xSeven = xSeven⁻¹ * X` for the certified matrices, where
`X = T * k` is an involution of `B` inverting `xSeven` (`T` the inverter of `P7T`).
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7W2

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native CFSG.Blueprint CFSG.KC.BM
  CFSG.KC.BM.P7R CFSG.LeanEval.Ore.P7K CFSG.LeanEval.Ore.P7T CFSG.KC.BM.P7W2
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

/-- the matrix of the word of the class representative -/
theorem bMat_r : bMat (gword [7, 7, 8, 7, 3, 2, 3, 0]) = stripMat v7 := by
  have e := stripMat_mul_of_allStrips (Ws := [CFSG.KC.BM.P7R.fi, CFSG.KC.BM.P7R.u1i, CFSG.KC.BM.P7R.fi, CFSG.KC.BM.SevenLocal.u1, CFSG.KC.BM.SevenLocal.f, CFSG.KC.BM.SevenLocal.u1, CFSG.KC.BM.SevenLocal.s3]) (C := v7)
    (by simp [wf_fi, wf_u1i, wf_fi, wf_u1, wf_f, wf_u1, wf_s3]) wf_fi (by bm_strips4 CFSG.KC.BM.P7W2.z_chainR 69)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e
  rw [← e]
  simp only [gword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    bMat_gl0, bMat_gl2, bMat_gl3, bMat_gl7, bMat_gl8, Matrix.mul_assoc]

/-- `X * C = C * X * R` for the certified matrices. -/
theorem facts : stripMat v13 * stripMat v25 = stripMat v25 * stripMat v13 * stripMat v7 := by
  rw [mul1 (C := v27) CFSG.KC.BM.P7W2.wf_v13 CFSG.KC.BM.P7W2.wf_v25 (by bm_strips4 CFSG.KC.BM.P7W2.c_v27 69),
    ← mul1 (C := v27) CFSG.KC.BM.P7W2.wf_v28 CFSG.KC.BM.P7W2.wf_v7 (by bm_strips4 CFSG.KC.BM.P7W2.c_fin 69),
    mul1 (C := v28) CFSG.KC.BM.P7W2.wf_v25 CFSG.KC.BM.P7W2.wf_v13 (by bm_strips4 CFSG.KC.BM.P7W2.c_v28 69)]

/-- `X * x = x⁻¹ * X` for the certified matrices. -/
theorem factsx : stripMat v13 * stripMat Seven.x = stripMat v26 * stripMat v13 := by
  rw [mul1 (C := v29) CFSG.KC.BM.P7W2.wf_v13 CFSG.KC.BM.Seven.wf_x (by bm_strips4 CFSG.KC.BM.P7W2.c_fin2 69),
    mul1 (C := v29) CFSG.KC.BM.P7W2.wf_v26 CFSG.KC.BM.P7W2.wf_v13 (by bm_strips4 CFSG.KC.BM.P7W2.c_v29 69)]

theorem xmul : stripMat Seven.x * stripMat v26 = 1 :=
  stripMat_mul1_one CFSG.KC.BM.Seven.wf_x CFSG.KC.BM.P7W2.wf_v26 (by bm_strips4 CFSG.KC.BM.P7W2.c_v26 69)

/-- **Witness**: an involution `X` inverting `xSeven` and `C` with `X * C = C * X * gword [7, 7, 8, 7, 3, 2, 3, 0]`. -/
theorem wit : ∃ X C : NativeSporadic.B, X * xSeven = xSeven⁻¹ * X ∧
    X * C = C * X * gword [7, 7, 8, 7, 3, 2, 3, 0] := by
  have hR := bMat_regs_of_regsOK regs_ok
  have vX : bMat (prog.foldl insStepG p7Init 702) = stripMat v13 := hR 0 (by norm_num)
  have vC : bMat (prog.foldl insStepG p7Init 710) = stripMat v25 := hR 1 (by norm_num)
  have vI : bMat (prog.foldl insStepG p7Init 711) = stripMat v26 := hR 3 (by norm_num)
  have hxi : prog.foldl insStepG p7Init 711 = xSeven⁻¹ := by
    refine eq_inv_of_mul_eq_one_right (bMat_injective ?_)
    rw [map_mul, map_one, bMat_xSeven, vI]
    exact xmul
  refine ⟨prog.foldl insStepG p7Init 702, prog.foldl insStepG p7Init 710, ?_, ?_⟩
  · rw [← hxi]
    exact bMat_injective (by rw [map_mul, map_mul, vX, vI, bMat_xSeven]; exact factsx)
  · exact bMat_injective (by rw [map_mul, map_mul, map_mul, vX, vC, bMat_r]; exact facts)

end CFSG.LeanEval.Ore.P7W2
