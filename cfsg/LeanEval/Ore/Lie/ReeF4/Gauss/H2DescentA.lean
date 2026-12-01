module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiDataA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop

/-!
# P7 part 2 (orbit A): explicit low coordinates of `Y_A(c) q Y_A(c)⁻¹`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ZA_row_0 : ZA.getD 0 [] = [] := by decide +kernel

theorem ZA_row_1 : ZA.getD 1 [] = [[1], [3, 24]] := by decide +kernel

theorem ZA_row_2 : ZA.getD 2 [] = [[2], [3, 13, 24], [4, 24, 25], [5, 24], [7, 25]] := by decide +kernel

theorem ZA_row_3 : ZA.getD 3 [] = [[3]] := by decide +kernel

theorem ZA_row_4 : ZA.getD 4 [] = [[4]] := by decide +kernel

theorem ZA_row_5 : ZA.getD 5 [] = [[3, 15, 25], [4, 25], [5]] := by decide +kernel

theorem ZA_row_6 : ZA.getD 6 [] = [[3, 3, 4, 15, 24, 24, 25], [3, 4, 4, 24, 24, 25], [3, 4, 5, 24, 24], [3, 5, 7, 24], [3, 7, 7, 25], [4, 16, 24, 24, 25], [4, 17, 25], [4, 19, 24, 24], [6], [8, 24]] := by decide +kernel

theorem ZA_row_7 : ZA.getD 7 [] = [[4, 24], [7]] := by decide +kernel

theorem ZA_row_8 : ZA.getD 8 [] = [[3, 3, 4, 15, 24, 25], [3, 3, 7, 15, 25], [3, 4, 4, 24, 25], [3, 4, 5, 24], [3, 4, 7, 25], [8]] := by decide +kernel

theorem ZA_row_9 : ZA.getD 9 [] = [[3, 3, 15, 24, 25], [3, 4, 24, 25], [3, 5, 24], [3, 7, 25], [9], [10, 25], [16, 24, 25], [19, 24]] := by decide +kernel

theorem ZA_row_10 : ZA.getD 10 [] = [[3, 3, 15, 24], [10], [16, 24]] := by decide +kernel

theorem ZA_row_11 : ZA.getD 11 [] = [[3, 4, 15, 24, 25], [3, 5, 15, 24], [3, 7, 15, 25], [4, 4, 24, 25], [4, 7, 25], [11], [22, 24]] := by decide +kernel

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem YA_conj_deep (c : K) (x : Fin 12 → K) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) :
    ∃ x' : Fin 12 → K, reeF4Y hK c * ucElt hK x * (reeF4Y hK c)⁻¹ = ucElt hK x' ∧
      x' 0 = 0 ∧ x' 1 = 0 ∧ x' 2 = largeReeSigma m c * (x 4 * c + x 7) ∧ x' 3 = 0 ∧
      x' 4 = x 4 ∧ x' 5 = x 4 * largeReeSigma m c ∧ x' 7 = x 7 + c * x 4 ∧ x' 8 = x 8 ∧
      x' 9 = x 10 * largeReeSigma m c + c * largeReeSigma m c * largeReeSigma m (x 4) +
        c * largeReeSigma m (x 7) ∧
      x' 10 = x 10 + c * largeReeSigma m (x 4) ∧
      x' 6 = x 6 + c * x 8 + x 4 * largeReeSigma m (x 4) * c ^ 2 * largeReeSigma m c +
        x 4 * largeReeSigma m (x 7) * c ^ 2 ∧
      x' 11 = x 11 + c * largeReeSigma m (x 10) + x 4 ^ 2 * c * largeReeSigma m c +
        x 4 * x 7 * largeReeSigma m c := by
  have hxc : xiA m c x 24 = c := rfl
  have hsc : xiA m c x 25 = largeReeSigma m c := rfl
  have hx0 : xiA m c x 0 = x 0 := rfl
  have hx1 : xiA m c x 1 = x 1 := rfl
  have hx2 : xiA m c x 2 = x 2 := rfl
  have hx3 : xiA m c x 3 = x 3 := rfl
  have hx4 : xiA m c x 4 = x 4 := rfl
  have hx5 : xiA m c x 5 = x 5 := rfl
  have hx6 : xiA m c x 6 = x 6 := rfl
  have hx7 : xiA m c x 7 = x 7 := rfl
  have hx8 : xiA m c x 8 = x 8 := rfl
  have hx9 : xiA m c x 9 = x 9 := rfl
  have hx10 : xiA m c x 10 = x 10 := rfl
  have hx11 : xiA m c x 11 = x 11 := rfl
  have hs0 : xiA m c x 12 = largeReeSigma m (x 0) := rfl
  have hs1 : xiA m c x 13 = largeReeSigma m (x 1) := rfl
  have hs2 : xiA m c x 14 = largeReeSigma m (x 2) := rfl
  have hs3 : xiA m c x 15 = largeReeSigma m (x 3) := rfl
  have hs4 : xiA m c x 16 = largeReeSigma m (x 4) := rfl
  have hs5 : xiA m c x 17 = largeReeSigma m (x 5) := rfl
  have hs6 : xiA m c x 18 = largeReeSigma m (x 6) := rfl
  have hs7 : xiA m c x 19 = largeReeSigma m (x 7) := rfl
  have hs8 : xiA m c x 20 = largeReeSigma m (x 8) := rfl
  have hs9 : xiA m c x 21 = largeReeSigma m (x 9) := rfl
  have hs10 : xiA m c x 22 = largeReeSigma m (x 10) := rfl
  have hs11 : xiA m c x 23 = largeReeSigma m (x 11) := rfl
  have key := psiA_spec hK c x h0
  rw [reeF4Y_eq hK c]
  refine ⟨fun k => polyEval (xiA m c x) (ZA.getD k []), key, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show polyEval (xiA m c x) (ZA.getD 0 []) = _
    simp only [ZA_row_0, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 1 []) = _
    simp only [ZA_row_1, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 2 []) = _
    simp only [ZA_row_2, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 3 []) = _
    simp only [ZA_row_3, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 4 []) = _
    simp only [ZA_row_4, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 5 []) = _
    simp only [ZA_row_5, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 7 []) = _
    simp only [ZA_row_7, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 8 []) = _
    simp only [ZA_row_8, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 9 []) = _
    simp only [ZA_row_9, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 10 []) = _
    simp only [ZA_row_10, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 6 []) = _
    simp only [ZA_row_6, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring
  · show polyEval (xiA m c x) (ZA.getD 11 []) = _
    simp only [ZA_row_11, polyEval_cons, polyEval_nil, monoEval_cons, monoEval_nil, mul_one, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hxc, hsc, h0, h1, h2, h3, h5, h9, sigma_zero']
    try ring

end CFSG.LeanEval.Ore
