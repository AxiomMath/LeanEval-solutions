module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelGoodInv

/-!
# Rank-one algebra for the singular `GoodFlip`

Pure `3 × 3` identities for `a₂ = (1 + v ζᵀ) a` with `ζ ⬝ v = 0`, `a = μ•1` or `a = 1 + n νᵀ`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2]

theorem det_vecMulVec3 (v ζ : Fin 3 → K) : (Matrix.vecMulVec v ζ).det = 0 := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]; ring

theorem det_two_outer (n ν v ρ : Fin 3 → K) :
    (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ).det = 0 := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]; ring

theorem det_one_add_outer {v ζ : Fin 3 → K} (h : ζ ⬝ᵥ v = 0) :
    (1 + Matrix.vecMulVec v ζ).det = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]
  linear_combination h

theorem det_smul_one_add_outer (c : K) {v ζ : Fin 3 → K} (h : ζ ⬝ᵥ v = 0) :
    (c • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v ζ).det = c ^ 3 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]
  linear_combination c ^ 2 * h

theorem exists_ne_zero_of {x : Fin 3 → K} (h : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra hc; push Not at hc; exact h (funext hc)

theorem vecMulVec_eq_zero_iff {v ζ : Fin 3 → K} :
    Matrix.vecMulVec v ζ = 0 ↔ v = 0 ∨ ζ = 0 := by
  constructor
  · intro h
    by_contra hc; push Not at hc
    obtain ⟨i, hi⟩ := exists_ne_zero_of hc.1
    obtain ⟨j, hj⟩ := exists_ne_zero_of hc.2
    have := congrFun (congrFun h i) j
    simp [Matrix.vecMulVec_apply] at this
    tauto
  · rintro (rfl | rfl) <;> simp

/-- Scalar core `a = μ•1`. -/
theorem okcore_scalar_flip {μ : K} (hμ1 : μ ≠ 1) (hμ3 : μ ^ 3 = 1) {v ζ : Fin 3 → K}
    (hv : v ≠ 0) (hζ0 : ζ ≠ 0) (hζ : ζ ⬝ᵥ v = 0) :
    OKcore ((1 + Matrix.vecMulVec v ζ) * (μ • (1 : Matrix (Fin 3) (Fin 3) K))) := by
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hμ3
  have hform : (1 + Matrix.vecMulVec v ζ) * (μ • (1 : Matrix (Fin 3) (Fin 3) K)) =
      μ • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v (μ • ζ) := by
    rw [Matrix.mul_smul, mul_one, smul_add]
    congr 1
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hζ' : (μ • ζ) ⬝ᵥ v = 0 := by rw [smul_dotProduct, hζ]; simp
  rw [hform]
  have hc : ∀ c : K, (c • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v (μ • ζ)).det = c ^ 3 :=
    fun c => det_smul_one_add_outer c hζ'
  refine ⟨by rw [hc, hμ3], fun ν' hν1 hν3 h => ?_, fun hsq => ?_⟩
  · have h2 : Matrix.vecMulVec v (μ • ζ) = (ν' - μ) • (1 : Matrix (Fin 3) (Fin 3) K) := by
      rw [sub_smul, ← h]; abel
    have h3 := congrArg Matrix.det h2
    rw [det_vecMulVec3] at h3
    simp at h3
    have : ν' = μ := by
      have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h3.symm
      exact sub_eq_zero.1 this
    subst this
    rw [sub_self, zero_smul, vecMulVec_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · exact hv h2
    · exact hζ0 ((smul_eq_zero.1 h2).resolve_left hμ0)
  · exfalso
    have hd : (μ • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v (μ • ζ) - 1).det = 0 := by
      have := congrArg Matrix.det hsq
      rw [Matrix.det_mul] at this
      simpa using this
    have : μ • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v (μ • ζ) - 1 =
        (μ - 1) • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v (μ • ζ) := by
      rw [sub_smul, one_smul]; abel
    rw [this, hc] at hd
    exact hμ1 (sub_eq_zero.1 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 hd))

end CFSG.LeanEval.Ore.SUn
