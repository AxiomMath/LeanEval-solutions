module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiS
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop

/-!
# P7 part 2 (orbit S): explicit low coordinates of `Y_S(t,v) q Y_S(t,v)⁻¹`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ZS_row_0 : ZS.getD 0 [] = [[0], [3, 24], [5, 24, 26], [5, 25], [9, 24, 24, 26], [9, 24, 25], [9, 27]] := by decide +kernel

theorem ZS_row_1 : ZS.getD 1 [] = [] := by decide +kernel

theorem ZS_row_2 : ZS.getD 2 [] = [] := by decide +kernel

theorem ZS_row_3 : ZS.getD 3 [] = [[3], [5, 26], [9, 25]] := by decide +kernel

theorem ZS_row_4 : ZS.getD 4 [] = [[4], [5, 15, 26], [5, 17, 24, 24, 26], [5, 17, 27], [5, 21, 24, 24, 26, 26], [5, 21, 25, 25], [5, 21, 26, 27], [6, 24, 24, 26], [6, 24, 25], [6, 27], [7, 9, 24, 24, 26], [7, 9, 24, 25], [7, 9, 27], [9, 15, 25], [9, 17, 24, 24, 24, 26], [9, 17, 24, 27], [9, 21, 24, 24, 24, 26, 26], [9, 21, 24, 25, 25], [9, 21, 24, 26, 27], [10, 24], [11, 24, 26], [11, 25]] := by decide +kernel

theorem ZS_row_5 : ZS.getD 5 [] = [[5], [9, 24]] := by decide +kernel

theorem ZS_row_6 : ZS.getD 6 [] = [[6], [9, 17, 24], [9, 21, 24, 26], [9, 21, 25]] := by decide +kernel

theorem ZS_row_7 : ZS.getD 7 [] = [[7], [17, 24], [21, 24, 26], [21, 25]] := by decide +kernel

theorem ZS_row_8 : ZS.getD 8 [] = [[5, 5, 7, 26], [5, 5, 17, 25], [5, 5, 21, 24, 26, 26], [5, 5, 21, 25, 26], [6, 9, 24, 24, 26], [6, 9, 24, 25], [6, 9, 27], [7, 9, 9, 24, 25], [8], [9, 9, 17, 24, 24, 24, 26], [9, 9, 17, 24, 27], [9, 9, 21, 24, 24, 24, 26, 26], [9, 9, 21, 24, 24, 25, 26], [9, 9, 21, 24, 26, 27], [9, 9, 21, 25, 27], [9, 10, 24], [9, 11, 24, 26], [9, 11, 25], [18, 24, 26], [18, 25], [19, 21, 24, 26], [19, 21, 25], [23, 24]] := by decide +kernel

theorem ZS_row_9 : ZS.getD 9 [] = [[9]] := by decide +kernel

theorem ZS_row_10 : ZS.getD 10 [] = [[6, 25], [7, 9, 25], [9, 17, 24, 24, 26], [9, 17, 27], [9, 21, 24, 24, 26, 26], [9, 21, 25, 25], [9, 21, 26, 27], [10], [11, 26]] := by decide +kernel

theorem ZS_row_11 : ZS.getD 11 [] = [[6, 24], [7, 9, 24], [9, 17, 24, 24], [9, 21, 27], [11]] := by decide +kernel

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem YS_conj_deep (t v : K) (x : Fin 12 → K) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) :
    ∃ x' : Fin 12 → K,
      (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) *
        ucElt hK x * (relNrepHom K m (blockGen 1) * reeXS hK t v *
          (relNrepHom K m (blockGen 1))⁻¹)⁻¹ = ucElt hK x' ∧
      x' 0 = 0 ∧ x' 1 = 0 ∧ x' 2 = 0 ∧ x' 3 = 0 ∧ x' 5 = 0 ∧ x' 9 = 0 ∧
      x' 10 = x 10 + x 6 * v + x 11 * largeReeSigma m t ∧ x' 6 = x 6 ∧ x' 11 = x 11 + x 6 * t := by
  have hxt : xiS m t v x 24 = t := rfl
  have hxv : xiS m t v x 25 = v := rfl
  have hst : xiS m t v x 26 = largeReeSigma m t := rfl
  have hsv : xiS m t v x 27 = largeReeSigma m v := rfl
  have hx0 : xiS m t v x 0 = x 0 := rfl
  have hx1 : xiS m t v x 1 = x 1 := rfl
  have hx2 : xiS m t v x 2 = x 2 := rfl
  have hx3 : xiS m t v x 3 = x 3 := rfl
  have hx4 : xiS m t v x 4 = x 4 := rfl
  have hx5 : xiS m t v x 5 = x 5 := rfl
  have hx6 : xiS m t v x 6 = x 6 := rfl
  have hx7 : xiS m t v x 7 = x 7 := rfl
  have hx8 : xiS m t v x 8 = x 8 := rfl
  have hx9 : xiS m t v x 9 = x 9 := rfl
  have hx10 : xiS m t v x 10 = x 10 := rfl
  have hx11 : xiS m t v x 11 = x 11 := rfl
  have hs0 : xiS m t v x 12 = largeReeSigma m (x 0) := rfl
  have hs1 : xiS m t v x 13 = largeReeSigma m (x 1) := rfl
  have hs2 : xiS m t v x 14 = largeReeSigma m (x 2) := rfl
  have hs3 : xiS m t v x 15 = largeReeSigma m (x 3) := rfl
  have hs4 : xiS m t v x 16 = largeReeSigma m (x 4) := rfl
  have hs5 : xiS m t v x 17 = largeReeSigma m (x 5) := rfl
  have hs6 : xiS m t v x 18 = largeReeSigma m (x 6) := rfl
  have hs7 : xiS m t v x 19 = largeReeSigma m (x 7) := rfl
  have hs8 : xiS m t v x 20 = largeReeSigma m (x 8) := rfl
  have hs9 : xiS m t v x 21 = largeReeSigma m (x 9) := rfl
  have hs10 : xiS m t v x 22 = largeReeSigma m (x 10) := rfl
  have hs11 : xiS m t v x 23 = largeReeSigma m (x 11) := rfl
  have key := psiS_spec hK t v x h1 h2
  refine ⟨fun k => polyEval (xiS m t v x) (ZS.getD k []), key, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show polyEval (xiS m t v x) (ZS.getD 0 []) = _
    simp only [ZS_row_0, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 1 []) = _
    simp only [ZS_row_1, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 2 []) = _
    simp only [ZS_row_2, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 3 []) = _
    simp only [ZS_row_3, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 5 []) = _
    simp only [ZS_row_5, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 9 []) = _
    simp only [ZS_row_9, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 10 []) = _
    simp only [ZS_row_10, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 6 []) = _
    simp only [ZS_row_6, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiS m t v x) (ZS.getD 11 []) = _
    simp only [ZS_row_11, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxt, hxv, hst, hsv, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring

end CFSG.LeanEval.Ore
