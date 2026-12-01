module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.Corner1
public import LeanEval.Ore.Lie.PSL.SmallField.F3.CornerWit
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiRho4

/-!
`n = 4`, `rank (A - 1) = 3`, `rank (A + 1) = 2`: the corner, via the adapted basis and the witness table.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem NFm_apply (v : Fin 4 → K) :
    (cornerNF - 1 : Matrix (Fin 4) (Fin 4) K) *ᵥ v = ![v 1, 0, -2 * v 2, -2 * v 3] := by
  ext i
  fin_cases i <;> simp [cornerNF, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply] <;> ring

theorem NFp_apply (v : Fin 4 → K) :
    (cornerNF + 1 : Matrix (Fin 4) (Fin 4) K) *ᵥ v = ![2 * v 0 + v 1, 2 * v 1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [cornerNF, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply,
      one_add_one_eq_two]

theorem zero4 : (![0, 0, 0, 0] : Fin 4 → K) = 0 := by
  ext i; fin_cases i <;> rfl

theorem dot4 (a b : Fin 4 → K) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  simp [dotProduct, Fin.sum_univ_four]

theorem four_hi_corner (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hρ : (A - 1).rank = 3)
    (hN2 : (A + 1).rank = 2) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  obtain ⟨S, hSu, hAS⟩ := corner_basis hK A hA.1 hρ hN2
  have hm2 : (-2 : K) = 1 := by
    have h3 := hi_three_eq_zero hK
    linear_combination -h3
  have h2ne : (2 : K) ≠ 0 := by
    intro h
    have h3 := hi_three_eq_zero hK
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSu
  have h2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSu
  have hc' : S⁻¹ *ᵥ c0 ≠ 0 := by
    intro h; apply hc
    have := congrArg (fun v => S *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, h2] using this
  have hr' : r0 ᵥ* S ≠ 0 := by
    intro h; apply hr
    have := congrArg (fun v => v ᵥ* S⁻¹) h
    simpa [Matrix.vecMul_vecMul, h2] using this
  obtain ⟨u', l', k1, k2, k3, k4, k5, k6, k7⟩ := corner_witness hK _ _ hc' hr'
  have hMS : (A - 1) * S = S * (cornerNF - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hAS, Matrix.one_mul, Matrix.mul_one]
  have hNS : (A + 1) * S = S * (cornerNF + 1) := by
    rw [Matrix.add_mul, Matrix.mul_add, hAS, Matrix.one_mul, Matrix.mul_one]
  have hinjS : ∀ v w : Fin 4 → K, S *ᵥ v = S *ᵥ w → v = w := by
    intro v w h
    have := congrArg (fun x => S⁻¹ *ᵥ x) h
    simpa [Matrix.mulVec_mulVec, h1] using this
  set u := S *ᵥ u' with hu
  set l := l' ᵥ* S⁻¹ with hl
  have hMu : (A - 1) *ᵥ u = S *ᵥ ((cornerNF - 1) *ᵥ u') := by
    rw [hu, Matrix.mulVec_mulVec, hMS, ← Matrix.mulVec_mulVec]
  have hNu : ∀ w : Fin 4 → K, (A + 1) *ᵥ (S *ᵥ w) = S *ᵥ ((cornerNF + 1) *ᵥ w) := by
    intro w; rw [Matrix.mulVec_mulVec, hNS, ← Matrix.mulVec_mulVec]
  have hMu' : ∀ w : Fin 4 → K, (A - 1) *ᵥ (S *ᵥ w) = S *ᵥ ((cornerNF - 1) *ᵥ w) := by
    intro w; rw [Matrix.mulVec_mulVec, hMS, ← Matrix.mulVec_mulVec]
  have hdot : ∀ w : Fin 4 → K, l ⬝ᵥ (S *ᵥ w) = l' ⬝ᵥ w := by
    intro w
    rw [hl, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have hlz : ∀ w : Fin 4 → K, l ⬝ᵥ (S *ᵥ w) = l' ⬝ᵥ w := hdot
  have hker : ∀ w : Fin 4 → K, S *ᵥ w = 0 → w = 0 := by
    intro w h
    exact hinjS w 0 (by rw [h, Matrix.mulVec_zero])
  refine split_exists3_of_pair 2 A hA c0 r0 u l ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hu, hdot, dot4]; exact k3
  · rw [hu, Matrix.dotProduct_mulVec, dot4]; exact k1
  · rw [hl, ← Matrix.dotProduct_mulVec, dot4]; exact k5
  · rw [hMu]
    intro h
    have h0 := congrFun (hker _ h) 2
    have h1' := congrFun (hker _ h) 3
    rw [NFm_apply] at h0 h1'
    simp only [Matrix.cons_val, Pi.zero_apply, hm2, one_mul] at h0 h1'
    rcases k2 with h2' | h3'
    · exact h2' (by simpa using h0)
    · exact h3' (by simpa using h1')
  · rw [hMu, hdot, NFm_apply, dot4]
    simp only [Matrix.cons_val, Fin.isValue, hm2, one_mul, mul_zero, add_zero]
    simpa using k4
  · intro h
    have h' := congrArg (fun v => v ⬝ᵥ (S *ᵥ Pi.single 1 1)) h
    simp only [Pi.zero_apply, zero_dotProduct] at h'
    rw [← Matrix.dotProduct_mulVec, hMu', hdot, NFm_apply, dot4] at h'
    simp [hm2] at h'
    exact k6 h'
  · right; left
    refine ⟨hρ, S *ᵥ Pi.single 0 1, ?_, ?_⟩
    · rw [hMu', NFm_apply]; simp [zero4]
    · rw [hdot, dot4]; simpa using k6
  · right; right
    refine ⟨hN2, ?_, ?_⟩
    · rcases k7 with h2' | h3'
      · refine ⟨S *ᵥ Pi.single 2 1, ?_, ?_⟩
        · rw [hNu, NFp_apply]; simp [zero4]
        · rw [hdot, dot4]; simpa using h2'
      · refine ⟨S *ᵥ Pi.single 3 1, ?_, ?_⟩
        · rw [hNu, NFp_apply]; simp [zero4]
        · rw [hdot, dot4]; simpa using h3'
    · intro y hy
      have hNuy : (A + 1) *ᵥ (u - y) = u := by
        rw [Matrix.mulVec_sub, hy, add_mulVec, one_mulVec]; abel
      set w := S⁻¹ *ᵥ (u - y) with hw
      have hSw : S *ᵥ w = u - y := by
        rw [hw, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      have : S *ᵥ ((cornerNF + 1) *ᵥ w) = S *ᵥ u' := by
        rw [← hNu, hSw, hNuy]
      have hq := hinjS _ _ this
      rw [NFp_apply] at hq
      have h2' := congrFun hq 2
      have h3' := congrFun hq 3
      simp at h2' h3'
      rcases k2 with k | k
      · exact k h2'.symm
      · exact k h3'.symm

end CFSG.LeanEval.Ore.F3
