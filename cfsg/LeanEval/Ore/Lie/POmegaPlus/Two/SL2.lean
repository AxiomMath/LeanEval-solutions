module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Conj

/-!
# A non-scalar `a ∈ SL₂(K)` is conjugate to a matrix with `(1,1)`-entry `1`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K]

theorem exists_good_vector (a : Matrix (Fin 2) (Fin 2) K) (hns : ¬ ∃ α : K, a = α • 1) :
    ∃ u0 u1 : K, u0 * (a 1 0 * u0 + a 1 1 * u1) - u1 * (a 0 0 * u0 + a 0 1 * u1) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hns
  have h1 := hcon 1 0
  have h2 := hcon 0 1
  have h3 := hcon 1 1
  simp at h1 h2 h3
  refine ⟨a 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp
  all_goals first | exact h1 | exact h2 | linear_combination h3 - h1 + h2

/-- `(p a p⁻¹)₁₁ = 1` for a suitable `p` of determinant `1`. -/
theorem exists_conj_entry_one (a : Matrix (Fin 2) (Fin 2) K) (hns : ¬ ∃ α : K, a = α • 1) :
    ∃ p : Matrix (Fin 2) (Fin 2) K, p.det = 1 ∧ (p * a * p⁻¹) 1 1 = 1 := by
  obtain ⟨u0, u1, hd⟩ := exists_good_vector a hns
  set d := u0 * (a 1 0 * u0 + a 1 1 * u1) - u1 * (a 0 0 * u0 + a 0 1 * u1) with hdd
  -- w₀ with det[u, w₀] = 1
  obtain ⟨x0, x1, hx⟩ : ∃ x0 x1 : K, u0 * x1 - u1 * x0 = 1 := by
    by_cases h0 : u0 = 0
    · have h1 : u1 ≠ 0 := by
        intro h1; apply hd; rw [hdd, h0, h1]; simp
      exact ⟨-(u1⁻¹), 0, by rw [h0]; simp [h1]⟩
    · exact ⟨0, u0⁻¹, by simp [h0]⟩
  set s := (1 - (u0 * (a 1 0 * x0 + a 1 1 * x1) - u1 * (a 0 0 * x0 + a 0 1 * x1))) / d with hs
  set w0 := x0 + s * u0
  set w1 := x1 + s * u1
  have hdetP : u0 * w1 - u1 * w0 = 1 := by
    simp only [w0, w1]; linear_combination hx
  have hent : u0 * (a 1 0 * w0 + a 1 1 * w1) - u1 * (a 0 0 * w0 + a 0 1 * w1) = 1 := by
    simp only [w0, w1]
    have : s * d = 1 - (u0 * (a 1 0 * x0 + a 1 1 * x1) - u1 * (a 0 0 * x0 + a 0 1 * x1)) := by
      rw [hs]; field_simp
    linear_combination this
  set p : Matrix (Fin 2) (Fin 2) K := !![w1, -w0; -u1, u0] with hp
  set P : Matrix (Fin 2) (Fin 2) K := !![u0, w0; u1, w1] with hP
  have hpP : p * P = 1 := by
    rw [hp, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdetP
    · ring
    · ring
    · linear_combination hdetP
  refine ⟨p, ?_, ?_⟩
  · rw [hp, Matrix.det_fin_two_of]; linear_combination hdetP
  · rw [Matrix.inv_eq_right_inv hpP, hp, hP]
    conv_lhs => rw [Matrix.eta_fin_two a]
    simp [Matrix.mul_fin_two]
    linear_combination hent

end CFSG.LeanEval.Ore
