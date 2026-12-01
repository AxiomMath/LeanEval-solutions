module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelTrans
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelRowSpace
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelNil
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelGoodFlip

/-!
# `GoodFlip` for singular `S`
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

/-- The rank-one flip: for `v ∈ ker S` and any `x`, `1 + T S = 1 + v ζᵀ` has determinant `1`. -/
theorem sing_flip (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    {v : Fin 3 → K} (hv : S.mulVec v = 0) (x : Fin 3 → K) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧
      1 + T * S = 1 + Matrix.vecMulVec v (zeta σ S x) ∧ (1 + T * S).det = 1 := by
  refine ⟨Tfam σ x v, Tfam_herm σ hσσ x v, ?_, ?_⟩
  · rw [Tfam_mul σ hσσ hS hv x]
  · rw [Tfam_mul σ hσσ hS hv x]
    exact det_one_add_outer (by simpa [dotProduct] using zeta_dot σ hσσ hS hv x)

theorem zeta_dot' (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    {v : Fin 3 → K} (hv : S.mulVec v = 0) (x : Fin 3 → K) : zeta σ S x ⬝ᵥ v = 0 := by
  simpa [dotProduct] using zeta_dot σ hσσ hS hv x

theorem zeta_single (l j : Fin 3) (S : Matrix (Fin 3) (Fin 3) K) :
    zeta σ S (Pi.single l 1) j = S l j := by
  simp [zeta, Pi.single_apply]

theorem exists_zeta_ne {S : Matrix (Fin 3) (Fin 3) K} (hS0 : S ≠ 0) :
    ∃ x, zeta σ S x ≠ 0 := by
  obtain ⟨l, j, hlj⟩ : ∃ l j, S l j ≠ 0 := by
    by_contra h; push Not at h; exact hS0 (by ext i j; exact h i j)
  refine ⟨Pi.single l 1, fun h => hlj ?_⟩
  rw [← zeta_single (σ := σ) l j S]
  exact congrFun h j

theorem exists_zeta_dot_ne {S : Matrix (Fin 3) (Fin 3) K} {n : Fin 3 → K}
    (hSn : S.mulVec n ≠ 0) : ∃ x, zeta σ S x ⬝ᵥ n ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, S.mulVec n l ≠ 0 := by
    by_contra h; push Not at h; exact hSn (funext h)
  refine ⟨Pi.single l 1, ?_⟩
  have : zeta σ S (Pi.single l 1) ⬝ᵥ n = S.mulVec n l := by
    simp only [dotProduct, Matrix.mulVec, zeta_single]
  rw [this]; exact hl

theorem good_flip_sing (hσσ : ∀ x, σ (σ x) = x) {S a : Matrix (Fin 3) (Fin 3) K}
    (hS : HermM σ S) (hS0 : S ≠ 0) (hdet : S.det = 0) (ha : a.det = 1) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧
      OKcore ((1 + T * S) * a) := by
  by_cases hok : OKcore a
  · refine ⟨0, ?_, by simp, by simpa using hok⟩
    unfold HermM; exact adjN_zero σ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hbad : (∃ μ : K, μ ≠ 1 ∧ μ ^ 3 = 1 ∧ a = μ • (1 : Matrix (Fin 3) (Fin 3) K)) ∨
      ((a - 1) * (a - 1) = 0 ∧ a ≠ 1) := by
    by_contra h
    push Not at h
    exact hok ⟨ha, h.1, h.2⟩
  rcases hbad with ⟨μ, hμ1, hμ3, rfl⟩ | ⟨hsq, ha1⟩
  · -- scalar core
    obtain ⟨x, hx⟩ := exists_zeta_ne (σ := σ) hS0
    obtain ⟨T, hT, hTe, hTd⟩ := sing_flip hσσ hS hv x
    exact ⟨T, hT, hTd, by rw [hTe]; exact okcore_scalar_flip hμ1 hμ3 hv0 hx (zeta_dot' hσσ hS hv x)⟩
  · -- transvection core
    obtain ⟨n, ν, hN, hνn⟩ := sq_zero_vecMulVec hsq
    have hN0 : a - 1 ≠ 0 := fun h => ha1 (sub_eq_zero.1 h)
    have haN : a = 1 + Matrix.vecMulVec n ν := by rw [← hN]; abel
    have hn : n ≠ 0 := fun h => hN0 (by rw [hN, h]; simp)
    have hν : ν ≠ 0 := fun h => hN0 (by rw [hN, h]; simp)
    rw [haN]
    by_cases hSn : S.mulVec n = 0
    · by_cases hker : ∀ w, S.mulVec w = 0 → ν ⬝ᵥ w = 0
      · obtain ⟨x, hx⟩ := exists_zeta_eq hσσ hS hker
        obtain ⟨T, hT, hTe, hTd⟩ := sing_flip hσσ hS hSn x
        refine ⟨T, hT, hTd, ?_⟩
        rw [hTe, hx]
        have : (1 + Matrix.vecMulVec n ν) * (1 + Matrix.vecMulVec n ν) = 1 := by
          have h1 := outer_mul_outer n ν n ν
          rw [hνn, zero_smul] at h1
          have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
          have h3 : Matrix.vecMulVec n ν + Matrix.vecMulVec n ν = 0 := by
            rw [← two_smul K (Matrix.vecMulVec n ν), h2, zero_smul]
          calc (1 + Matrix.vecMulVec n ν) * (1 + Matrix.vecMulVec n ν)
              = 1 + (Matrix.vecMulVec n ν + Matrix.vecMulVec n ν) +
                  Matrix.vecMulVec n ν * Matrix.vecMulVec n ν := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
            _ = 1 := by rw [h3, h1]; simp
        rw [this]; exact okcore_one
      · push Not at hker
        obtain ⟨w, hw, hνw⟩ := hker
        have hw0 : w ≠ 0 := fun h => hνw (by rw [h]; simp)
        obtain ⟨x, hx⟩ := exists_zeta_ne (σ := σ) hS0
        obtain ⟨T, hT, hTe, hTd⟩ := sing_flip hσσ hS hw x
        refine ⟨T, hT, hTd, ?_⟩
        rw [hTe]
        exact trans_ok hn hν hνn hw0 (zeta_dot' hσσ hS hw x)
          (Or.inr ⟨zeta_dot' hσσ hS hSn x, hνw, hx⟩)
    · obtain ⟨x, hx⟩ := exists_zeta_dot_ne (σ := σ) hSn
      obtain ⟨T, hT, hTe, hTd⟩ := sing_flip hσσ hS hv x
      refine ⟨T, hT, hTd, ?_⟩
      rw [hTe]
      exact trans_ok hn hν hνn hv0 (zeta_dot' hσσ hS hv x) (Or.inl hx)

/-- **`GoodFlip`**, from the two halves, under the field hypotheses of `good_flip_inv`. -/
theorem goodFlip_all (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    (hω : ∃ ω : K, σ ω = ω ∧ ω ≠ 1 ∧ ω ^ 3 = 1) : GoodFlip σ :=
  goodFlip_of (fun hS hd ha => good_flip_inv hσσ hN hω hS hd ha)
    (fun hS hS0 hd ha => good_flip_sing hσσ hS hS0 hd ha)

end CFSG.LeanEval.Ore.SUn
