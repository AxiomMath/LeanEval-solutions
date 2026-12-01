module

public import LeanEval.Ore.Sporadic.B.SlpB3.CuMod
public import LeanEval.Ore.Sporadic.B.SlpB3.CuWf
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck0
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck1
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck2
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck3
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck4
public import LeanEval.Ore.Sporadic.B.SlpB3.CuCheck5

/-!
# Cube words: the matrix certificate
`s_i = φ(u_i) · w_i(m₀, m₁)` has `s_i³ = 1` in `B` (4370-dim GF(2) model, `decide +kernel`).
-/

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem xB_0 : xB 0 = x0B := rfl
theorem xB_1 : xB 1 = x1B := rfl
theorem xB_2 : xB 2 = x2B := rfl
theorem xB_3 : xB 3 = x3B := rfl
theorem xB_4 : xB 4 = x4B := rfl
theorem xB_5 : xB 5 = x5B := rfl
theorem xB_6 : xB 6 = x6B := rfl
theorem xB_7 : xB 7 = x7B := rfl
theorem mB_0 : mB 0 = m0B := rfl
theorem mB_1 : mB 1 = m1B := rfl

theorem vMi0 : bMat (mB 0)⁻¹ = stripMat CFSG.KC.BM.SB3.MI0 := by
  have h1 : bMat (mB 0) * stripMat CFSG.KC.BM.SB3.MI0 = 1 := by
    rw [mB_0, vM0]; exact one1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_MI0 69)
  calc bMat (mB 0)⁻¹ = bMat (mB 0)⁻¹ * (bMat (mB 0) * stripMat CFSG.KC.BM.SB3.MI0) := by rw [h1, mul_one]
    _ = stripMat CFSG.KC.BM.SB3.MI0 := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
theorem vMi1 : bMat (mB 1)⁻¹ = stripMat CFSG.KC.BM.SB3.MI1 := by
  have h1 : bMat (mB 1) * stripMat CFSG.KC.BM.SB3.MI1 = 1 := by
    rw [mB_1, vM1]; exact one1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_MI1 69)
  calc bMat (mB 1)⁻¹ = bMat (mB 1)⁻¹ * (bMat (mB 1) * stripMat CFSG.KC.BM.SB3.MI1) := by rw [h1, mul_one]
    _ = stripMat CFSG.KC.BM.SB3.MI1 := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
theorem lt0 : bMat (ltrB conjB 0) = stripMat CFSG.KC.BM.SB3.M0 := vM0
theorem lt1 : bMat (ltrB conjB 1) = stripMat CFSG.KC.BM.SB3.M1 := vM1
theorem lt2 : bMat (ltrB conjB 2) = stripMat CFSG.KC.BM.SB3.MI0 := vMi0
theorem lt3 : bMat (ltrB conjB 3) = stripMat CFSG.KC.BM.SB3.MI1 := vMi1

theorem e_c_Cu0 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.Xs1 = stripMat CFSG.KC.BM.SB3.Cu0 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_Xs1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu0 69)

theorem e_c_Cu1 : stripMat CFSG.KC.BM.SB3.Cu0 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Cu1 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu0 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu1 69)

theorem e_c_Cu2 : stripMat CFSG.KC.BM.SB3.Cu1 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Cu2 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu1 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu2 69)

theorem e_c_Cu3 : stripMat CFSG.KC.BM.SB3.Cu2 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Cu3 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu2 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu3 69)

theorem e_c_Cu4 : stripMat CFSG.KC.BM.SB3.Cu3 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.Cu4 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu3 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu4 69)

theorem e_c_Cu5 : stripMat CFSG.KC.BM.SB3.Cu4 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu5 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu4 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu5 69)

theorem e_c_Cu6 : stripMat CFSG.KC.BM.SB3.Cu5 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu6 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu5 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu6 69)

theorem e_c_Cu7 : stripMat CFSG.KC.BM.SB3.Cu6 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu7 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu6 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu7 69)

theorem e_c_Cu8 : stripMat CFSG.KC.BM.SB3.Cu7 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu8 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu7 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu8 69)

theorem e_c_Cu9 : stripMat CFSG.KC.BM.SB3.Cu8 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu9 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu8 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu9 69)

theorem e_c_Cu10 : stripMat CFSG.KC.BM.SB3.Cu9 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu10 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu9 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu10 69)

theorem e_c_Cu11 : stripMat CFSG.KC.BM.SB3.Cu10 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu11 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu10 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu11 69)

theorem e_c_Cu12 : stripMat CFSG.KC.BM.SB3.Cu11 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu12 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu11 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu12 69)

theorem e_c_Cu13 : stripMat CFSG.KC.BM.SB3.Cu12 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu13 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu12 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu13 69)

theorem e_c_Cu14 : stripMat CFSG.KC.BM.SB3.Cu13 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu14 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu13 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu14 69)

theorem e_c_Cu15 : stripMat CFSG.KC.BM.SB3.Cu14 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu15 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu14 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu15 69)

theorem e_c_Cu16 : stripMat CFSG.KC.BM.SB3.Cu15 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu16 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu15 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu16 69)

theorem e_c_Cu17 : stripMat CFSG.KC.BM.SB3.Cu16 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu17 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu16 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu17 69)

theorem e_c_Cu18 : stripMat CFSG.KC.BM.SB3.Cu17 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu18 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu17 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu18 69)

theorem e_c_Cu19 : stripMat CFSG.KC.BM.SB3.Cu18 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu19 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu18 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu19 69)

theorem e_c_Cu20 : stripMat CFSG.KC.BM.SB3.Cu19 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu20 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu19 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu20 69)

theorem e_c_Cu21 : stripMat CFSG.KC.BM.SB3.Cu20 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu21 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu20 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu21 69)

theorem e_c_Cu22 : stripMat CFSG.KC.BM.SB3.Cu21 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu22 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu21 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu22 69)

theorem e_c_Cu23 : stripMat CFSG.KC.BM.SB3.Cu22 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu23 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu22 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu23 69)

theorem e_c_Cu24 : stripMat CFSG.KC.BM.SB3.Cu23 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu24 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu23 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu24 69)

theorem e_c_Cu25 : stripMat CFSG.KC.BM.SB3.Cu24 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu25 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu24 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu25 69)

theorem e_c_Cu26 : stripMat CFSG.KC.BM.SB3.Cu25 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu26 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu25 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu26 69)

theorem e_c_Cu27 : stripMat CFSG.KC.BM.SB3.Cu26 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu27 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu26 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu27 69)

theorem e_c_Cu28 : stripMat CFSG.KC.BM.SB3.Cu27 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu28 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu27 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu28 69)

theorem e_c_Cs0 : stripMat CFSG.KC.BM.SB3.Cu28 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cs0 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu28 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cs0 69)

theorem e_c_Cq0 : stripMat CFSG.KC.BM.SB3.Cs0 * stripMat CFSG.KC.BM.SB3.Cs0 = stripMat CFSG.KC.BM.SB3.Cq0 :=
  mul1 CFSG.KC.BM.SB3.wf_Cs0 CFSG.KC.BM.SB3.wf_Cs0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cq0 69)

theorem e_Cc0 : stripMat CFSG.KC.BM.SB3.Cs0 * stripMat CFSG.KC.BM.SB3.Cq0 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_Cs0 CFSG.KC.BM.SB3.wf_Cq0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cc0 69)

theorem phi_u0 : conjB.φ ⟨u0, 0⟩ = xB 0 ^ 2 * xB 1 ^ 2 * xB 2 ^ 1 * xB 3 ^ 2 * xB 4 ^ 0 * xB 5 ^ 0 * xB 6 ^ 2 * xB 7 ^ 2 * tB ^ 0 := by
  rw [conjB, conjDataOfRel_phi_apply]
  rfl

theorem mat_s0 : bMat (sWord conjB u0 repW0) = stripMat CFSG.KC.BM.SB3.Cs0 := by
  unfold sWord wordB
  rw [phi_u0]
  simp only [repW0, List.foldl_cons, List.foldl_nil, map_mul, map_pow, xB_0, xB_1, xB_2, xB_3, xB_4, xB_5, xB_6, xB_7, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, lt0, lt1, lt2, lt3, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Cu0, e_c_Cu1, e_c_Cu2, e_c_Cu3, e_c_Cu4, e_c_Cu5, e_c_Cu6, e_c_Cu7, e_c_Cu8, e_c_Cu9, e_c_Cu10, e_c_Cu11, e_c_Cu12, e_c_Cu13, e_c_Cu14, e_c_Cu15, e_c_Cu16, e_c_Cu17, e_c_Cu18, e_c_Cu19, e_c_Cu20, e_c_Cu21, e_c_Cu22, e_c_Cu23, e_c_Cu24, e_c_Cu25, e_c_Cu26, e_c_Cu27, e_c_Cu28, e_c_Cs0]

theorem sqC0 : stripMat CFSG.KC.BM.SB3.Cs0 ^ 2 = stripMat CFSG.KC.BM.SB3.Cq0 := by rw [sq]; exact e_c_Cq0

theorem cube0 : sWord conjB u0 repW0 ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, mat_s0, map_one, pow_succ', sqC0]
  exact e_Cc0

theorem e_c_Cu31 : stripMat CFSG.KC.BM.SB3.Xs1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Cu31 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu31 69)

theorem e_c_Cu32 : stripMat CFSG.KC.BM.SB3.Cu31 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.Cu32 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu31 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu32 69)

theorem e_c_Cu33 : stripMat CFSG.KC.BM.SB3.Cu32 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Cu33 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu32 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu33 69)

theorem e_c_Cu34 : stripMat CFSG.KC.BM.SB3.Cu33 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Cu34 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu33 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu34 69)

theorem e_c_Cu35 : stripMat CFSG.KC.BM.SB3.Cu34 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu35 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu34 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu35 69)

theorem e_c_Cu36 : stripMat CFSG.KC.BM.SB3.Cu35 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu36 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu35 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu36 69)

theorem e_c_Cu37 : stripMat CFSG.KC.BM.SB3.Cu36 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu37 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu36 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu37 69)

theorem e_c_Cu38 : stripMat CFSG.KC.BM.SB3.Cu37 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu38 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu37 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu38 69)

theorem e_c_Cu39 : stripMat CFSG.KC.BM.SB3.Cu38 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu39 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu38 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu39 69)

theorem e_c_Cu40 : stripMat CFSG.KC.BM.SB3.Cu39 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu40 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu39 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu40 69)

theorem e_c_Cu41 : stripMat CFSG.KC.BM.SB3.Cu40 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu41 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu40 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu41 69)

theorem e_c_Cu42 : stripMat CFSG.KC.BM.SB3.Cu41 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu42 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu41 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu42 69)

theorem e_c_Cu43 : stripMat CFSG.KC.BM.SB3.Cu42 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu43 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu42 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu43 69)

theorem e_c_Cu44 : stripMat CFSG.KC.BM.SB3.Cu43 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu44 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu43 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu44 69)

theorem e_c_Cu45 : stripMat CFSG.KC.BM.SB3.Cu44 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu45 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu44 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu45 69)

theorem e_c_Cu46 : stripMat CFSG.KC.BM.SB3.Cu45 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu46 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu45 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu46 69)

theorem e_c_Cu47 : stripMat CFSG.KC.BM.SB3.Cu46 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu47 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu46 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu47 69)

theorem e_c_Cu48 : stripMat CFSG.KC.BM.SB3.Cu47 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu48 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu47 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu48 69)

theorem e_c_Cu49 : stripMat CFSG.KC.BM.SB3.Cu48 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu49 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu48 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu49 69)

theorem e_c_Cu50 : stripMat CFSG.KC.BM.SB3.Cu49 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu50 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu49 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu50 69)

theorem e_c_Cu51 : stripMat CFSG.KC.BM.SB3.Cu50 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu51 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu50 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu51 69)

theorem e_c_Cu52 : stripMat CFSG.KC.BM.SB3.Cu51 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu52 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu51 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu52 69)

theorem e_c_Cu53 : stripMat CFSG.KC.BM.SB3.Cu52 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu53 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu52 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu53 69)

theorem e_c_Cu54 : stripMat CFSG.KC.BM.SB3.Cu53 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu54 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu53 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu54 69)

theorem e_c_Cu55 : stripMat CFSG.KC.BM.SB3.Cu54 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu55 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu54 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu55 69)

theorem e_c_Cu56 : stripMat CFSG.KC.BM.SB3.Cu55 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu56 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu55 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu56 69)

theorem e_c_Cu57 : stripMat CFSG.KC.BM.SB3.Cu56 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu57 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu56 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu57 69)

theorem e_c_Cu58 : stripMat CFSG.KC.BM.SB3.Cu57 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu58 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu57 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu58 69)

theorem e_c_Cs2 : stripMat CFSG.KC.BM.SB3.Cu58 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cs2 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu58 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cs2 69)

theorem e_c_Cq2 : stripMat CFSG.KC.BM.SB3.Cs2 * stripMat CFSG.KC.BM.SB3.Cs2 = stripMat CFSG.KC.BM.SB3.Cq2 :=
  mul1 CFSG.KC.BM.SB3.wf_Cs2 CFSG.KC.BM.SB3.wf_Cs2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cq2 69)

theorem e_Cc2 : stripMat CFSG.KC.BM.SB3.Cs2 * stripMat CFSG.KC.BM.SB3.Cq2 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_Cs2 CFSG.KC.BM.SB3.wf_Cq2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cc2 69)

theorem phi_u2 : conjB.φ ⟨u2, 0⟩ = xB 0 ^ 0 * xB 1 ^ 2 * xB 2 ^ 1 * xB 3 ^ 0 * xB 4 ^ 0 * xB 5 ^ 2 * xB 6 ^ 1 * xB 7 ^ 0 * tB ^ 2 := by
  rw [conjB, conjDataOfRel_phi_apply]
  rfl

theorem mat_s2 : bMat (sWord conjB u2 repW2) = stripMat CFSG.KC.BM.SB3.Cs2 := by
  unfold sWord wordB
  rw [phi_u2]
  simp only [repW2, List.foldl_cons, List.foldl_nil, map_mul, map_pow, xB_0, xB_1, xB_2, xB_3, xB_4, xB_5, xB_6, xB_7, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, lt0, lt1, lt2, lt3, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Cu31, e_c_Cu32, e_c_Cu33, e_c_Cu34, e_c_Cu35, e_c_Cu36, e_c_Cu37, e_c_Cu38, e_c_Cu39, e_c_Cu40, e_c_Cu41, e_c_Cu42, e_c_Cu43, e_c_Cu44, e_c_Cu45, e_c_Cu46, e_c_Cu47, e_c_Cu48, e_c_Cu49, e_c_Cu50, e_c_Cu51, e_c_Cu52, e_c_Cu53, e_c_Cu54, e_c_Cu55, e_c_Cu56, e_c_Cu57, e_c_Cu58, e_c_Cs2]

theorem sqC2 : stripMat CFSG.KC.BM.SB3.Cs2 ^ 2 = stripMat CFSG.KC.BM.SB3.Cq2 := by rw [sq]; exact e_c_Cq2

theorem cube2 : sWord conjB u2 repW2 ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, mat_s2, map_one, pow_succ', sqC2]
  exact e_Cc2

theorem e_c_Cu61 : stripMat CFSG.KC.BM.SB3.Cu0 * stripMat CFSG.KC.BM.SB3.Xs2 = stripMat CFSG.KC.BM.SB3.Cu61 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu0 CFSG.KC.BM.SB3.wf_Xs2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu61 69)

theorem e_c_Cu62 : stripMat CFSG.KC.BM.SB3.Cu61 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Cu62 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu61 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu62 69)

theorem e_c_Cu63 : stripMat CFSG.KC.BM.SB3.Cu62 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Cu63 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu62 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu63 69)

theorem e_c_Cu64 : stripMat CFSG.KC.BM.SB3.Cu63 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Cu64 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu63 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu64 69)

theorem e_c_Cu65 : stripMat CFSG.KC.BM.SB3.Cu64 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Cu65 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu64 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu65 69)

theorem e_c_Cu66 : stripMat CFSG.KC.BM.SB3.Cu65 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Cu66 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu65 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu66 69)

theorem e_c_Cu67 : stripMat CFSG.KC.BM.SB3.Cu66 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Cu67 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu66 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu67 69)

theorem e_c_Cu68 : stripMat CFSG.KC.BM.SB3.Cu67 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu68 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu67 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu68 69)

theorem e_c_Cu69 : stripMat CFSG.KC.BM.SB3.Cu68 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu69 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu68 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu69 69)

theorem e_c_Cu70 : stripMat CFSG.KC.BM.SB3.Cu69 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu70 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu69 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu70 69)

theorem e_c_Cu71 : stripMat CFSG.KC.BM.SB3.Cu70 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu71 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu70 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu71 69)

theorem e_c_Cu72 : stripMat CFSG.KC.BM.SB3.Cu71 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu72 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu71 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu72 69)

theorem e_c_Cu73 : stripMat CFSG.KC.BM.SB3.Cu72 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu73 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu72 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu73 69)

theorem e_c_Cu74 : stripMat CFSG.KC.BM.SB3.Cu73 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu74 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu73 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu74 69)

theorem e_c_Cu75 : stripMat CFSG.KC.BM.SB3.Cu74 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu75 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu74 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu75 69)

theorem e_c_Cu76 : stripMat CFSG.KC.BM.SB3.Cu75 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu76 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu75 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu76 69)

theorem e_c_Cu77 : stripMat CFSG.KC.BM.SB3.Cu76 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu77 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu76 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu77 69)

theorem e_c_Cu78 : stripMat CFSG.KC.BM.SB3.Cu77 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu78 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu77 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu78 69)

theorem e_c_Cu79 : stripMat CFSG.KC.BM.SB3.Cu78 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu79 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu78 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu79 69)

theorem e_c_Cu80 : stripMat CFSG.KC.BM.SB3.Cu79 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu80 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu79 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu80 69)

theorem e_c_Cu81 : stripMat CFSG.KC.BM.SB3.Cu80 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu81 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu80 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu81 69)

theorem e_c_Cu82 : stripMat CFSG.KC.BM.SB3.Cu81 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu82 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu81 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu82 69)

theorem e_c_Cu83 : stripMat CFSG.KC.BM.SB3.Cu82 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu83 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu82 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu83 69)

theorem e_c_Cu84 : stripMat CFSG.KC.BM.SB3.Cu83 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu84 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu83 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu84 69)

theorem e_c_Cu85 : stripMat CFSG.KC.BM.SB3.Cu84 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.Cu85 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu84 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu85 69)

theorem e_c_Cu86 : stripMat CFSG.KC.BM.SB3.Cu85 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu86 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu85 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu86 69)

theorem e_c_Cu87 : stripMat CFSG.KC.BM.SB3.Cu86 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu87 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu86 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu87 69)

theorem e_c_Cu88 : stripMat CFSG.KC.BM.SB3.Cu87 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.Cu88 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu87 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu88 69)

theorem e_c_Cu89 : stripMat CFSG.KC.BM.SB3.Cu88 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu89 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu88 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu89 69)

theorem e_c_Cu90 : stripMat CFSG.KC.BM.SB3.Cu89 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu90 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu89 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu90 69)

theorem e_c_Cu91 : stripMat CFSG.KC.BM.SB3.Cu90 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu91 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu90 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu91 69)

theorem e_c_Cu92 : stripMat CFSG.KC.BM.SB3.Cu91 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu92 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu91 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu92 69)

theorem e_c_Cu93 : stripMat CFSG.KC.BM.SB3.Cu92 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cu93 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu92 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu93 69)

theorem e_c_Cu94 : stripMat CFSG.KC.BM.SB3.Cu93 * stripMat CFSG.KC.BM.SB3.MI1 = stripMat CFSG.KC.BM.SB3.Cu94 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu93 CFSG.KC.BM.SB3.wf_MI1 (by bm_strips4 CFSG.KC.BM.SB3.c_Cu94 69)

theorem e_c_Cs3 : stripMat CFSG.KC.BM.SB3.Cu94 * stripMat CFSG.KC.BM.SB3.MI0 = stripMat CFSG.KC.BM.SB3.Cs3 :=
  mul1 CFSG.KC.BM.SB3.wf_Cu94 CFSG.KC.BM.SB3.wf_MI0 (by bm_strips4 CFSG.KC.BM.SB3.c_Cs3 69)

theorem e_c_Cq3 : stripMat CFSG.KC.BM.SB3.Cs3 * stripMat CFSG.KC.BM.SB3.Cs3 = stripMat CFSG.KC.BM.SB3.Cq3 :=
  mul1 CFSG.KC.BM.SB3.wf_Cs3 CFSG.KC.BM.SB3.wf_Cs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Cq3 69)

theorem e_Cc3 : stripMat CFSG.KC.BM.SB3.Cs3 * stripMat CFSG.KC.BM.SB3.Cq3 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_Cs3 CFSG.KC.BM.SB3.wf_Cq3 (by bm_strips4 CFSG.KC.BM.SB3.c_Cc3 69)

theorem phi_u3 : conjB.φ ⟨u3, 0⟩ = xB 0 ^ 2 * xB 1 ^ 2 * xB 2 ^ 2 * xB 3 ^ 2 * xB 4 ^ 1 * xB 5 ^ 1 * xB 6 ^ 1 * xB 7 ^ 1 * tB ^ 2 := by
  rw [conjB, conjDataOfRel_phi_apply]
  rfl

theorem mat_s3 : bMat (sWord conjB u3 repW3) = stripMat CFSG.KC.BM.SB3.Cs3 := by
  unfold sWord wordB
  rw [phi_u3]
  simp only [repW3, List.foldl_cons, List.foldl_nil, map_mul, map_pow, xB_0, xB_1, xB_2, xB_3, xB_4, xB_5, xB_6, xB_7, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, lt0, lt1, lt2, lt3, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Cu0, e_c_Cu61, e_c_Cu62, e_c_Cu63, e_c_Cu64, e_c_Cu65, e_c_Cu66, e_c_Cu67, e_c_Cu68, e_c_Cu69, e_c_Cu70, e_c_Cu71, e_c_Cu72, e_c_Cu73, e_c_Cu74, e_c_Cu75, e_c_Cu76, e_c_Cu77, e_c_Cu78, e_c_Cu79, e_c_Cu80, e_c_Cu81, e_c_Cu82, e_c_Cu83, e_c_Cu84, e_c_Cu85, e_c_Cu86, e_c_Cu87, e_c_Cu88, e_c_Cu89, e_c_Cu90, e_c_Cu91, e_c_Cu92, e_c_Cu93, e_c_Cu94, e_c_Cs3]

theorem sqC3 : stripMat CFSG.KC.BM.SB3.Cs3 ^ 2 = stripMat CFSG.KC.BM.SB3.Cq3 := by rw [sq]; exact e_c_Cq3

theorem cube3 : sWord conjB u3 repW3 ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, mat_s3, map_one, pow_succ', sqC3]
  exact e_Cc3

end CFSG.LeanEval.Ore.SlpB3
