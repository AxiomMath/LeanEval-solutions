module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
A rank-one matrix `u wᵀ` with `w ⬝ u = t` is conjugate to `Rt t = [[t,0,1],[0,0,0],[0,0,0]]`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix

variable {K : Type*} [Field K]

@[expose] def Rt (t : K) : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![t, 0, 1], ![0, 0, 0], ![0, 0, 0]]

theorem core2 (u w : Fin 3 → K) (hu : u ≠ 0) (hw2 : w 2 ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) K, IsUnit P.det ∧ vecMulVec u w * P = P * Rt (w ⬝ᵥ u) := by
  have hu2 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu; funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  by_cases h1 : u 1 ≠ 0
  · refine ⟨Matrix.of ![![u 0, 1, 0], ![u 1, 0, 0], ![u 2, -w 0 / w 2, 1 / w 2]], ?_, ?_⟩
    · rw [isUnit_iff_ne_zero, show (Matrix.of ![![u 0, 1, 0], ![u 1, 0, 0], ![u 2, -w 0 / w 2, 1 / w 2]] :
          Matrix (Fin 3) (Fin 3) K).det = -u 1 / w 2 by simp [Matrix.det_fin_three]; ring]
      exact div_ne_zero (neg_ne_zero.2 h1) hw2
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, vecMulVec_apply, Rt, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring
  by_cases h0 : u 0 ≠ 0
  · refine ⟨Matrix.of ![![u 0, 0, 0], ![u 1, 1, 0], ![u 2, -w 1 / w 2, 1 / w 2]], ?_, ?_⟩
    · rw [isUnit_iff_ne_zero, show (Matrix.of ![![u 0, 0, 0], ![u 1, 1, 0], ![u 2, -w 1 / w 2, 1 / w 2]] :
          Matrix (Fin 3) (Fin 3) K).det = u 0 / w 2 by simp [Matrix.det_fin_three]; ring]
      exact div_ne_zero h0 hw2
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, vecMulVec_apply, Rt, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring
  · push Not at h0 h1
    have h2 : u 2 ≠ 0 := by
      rcases hu2 with h | h | h
      · exact absurd h0 h
      · exact absurd h1 h
      · exact h
    refine ⟨Matrix.of ![![u 0, 1, 0], ![u 1, 0, 1], ![u 2, -w 0 / w 2, (1 - w 1) / w 2]], ?_, ?_⟩
    · rw [isUnit_iff_ne_zero, show (Matrix.of ![![u 0, 1, 0], ![u 1, 0, 1],
          ![u 2, -w 0 / w 2, (1 - w 1) / w 2]] : Matrix (Fin 3) (Fin 3) K).det = u 2 by
          simp [Matrix.det_fin_three, h0, h1]]
      exact h2
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, vecMulVec_apply, Rt, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

theorem rk1_conj (u w : Fin 3 → K) (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) K, IsUnit P.det ∧ vecMulVec u w * P = P * Rt (w ⬝ᵥ u) := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap j 2 with hσ
  have hσσ : ∀ a, σ (σ a) = a := fun a => Equiv.swap_apply_self _ _ _
  have hu' : (u ∘ σ) ≠ 0 := by
    intro h; apply hu; funext i
    have := congrFun h (σ i)
    simpa [hσσ] using this
  have hw2 : (w ∘ σ) 2 ≠ 0 := by simpa [hσ] using hj
  obtain ⟨P', hP'u, hP'⟩ := core2 (u ∘ σ) (w ∘ σ) hu' hw2
  have ht : (w ∘ σ) ⬝ᵥ (u ∘ σ) = w ⬝ᵥ u := by
    simp only [dotProduct]
    exact Equiv.sum_comp σ (fun c => w c * u c)
  rw [ht] at hP'
  refine ⟨P'.submatrix σ id, ?_, ?_⟩
  · rw [Matrix.det_permute]
    refine (isUnit_iff_ne_zero.2 ?_).mul hP'u
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · ext a b
    have h1 := congrFun (congrFun hP' (σ a)) b
    have h2 : (vecMulVec u w * P'.submatrix σ id) a b =
        (vecMulVec (u ∘ σ) (w ∘ σ) * P') (σ a) b := by
      simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.submatrix_apply, Function.comp_apply, id,
        hσσ]
      rw [← Equiv.sum_comp σ (fun c => u a * w c * P' (σ c) b)]
      simp [hσσ]
    rw [h2, h1]
    simp [Matrix.mul_apply]

end CFSG.LeanEval.Ore.SUn.Small2.Q3
