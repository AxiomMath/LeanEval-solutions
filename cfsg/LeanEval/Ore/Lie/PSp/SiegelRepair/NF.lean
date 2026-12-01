module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.LevMove
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normal form of a rank-one perturbation of a scalar

For `u, v ≠ 0` there is an invertible `R` with `R e_i = u` and `vᵀ R = t e_jᵀ` (with `(i,j,t)` as in
`nf_zero` / `nf_ne`), so that `R⁻¹ (1 + u vᵀ) R = 1 + t E_{ij}`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma det_one_add_vecMulVec' (x y : Fin n → K) : (1 + vecMulVec x y).det = 1 + y ⬝ᵥ x := by
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow]

lemma one_add_vecMulVec_mulVec (x y w : Fin n → K) :
    (1 + vecMulVec x y) *ᵥ w = w + (y ⬝ᵥ w) • x := by
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec]; simp

lemma vecMul_one_add_vecMulVec (x y w : Fin n → K) :
    w ᵥ* (1 + vecMulVec x y) = w + (w ⬝ᵥ x) • y := by
  rw [vecMul_add, vecMul_one, vecMul_vecMulVec]

/-- `R e_i = u` for an invertible `R`, when `u_i ≠ 0` -/
lemma pivot_mat (u : Fin n → K) (i : Fin n) (hi : u i ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) K, IsUnit R.det ∧ R *ᵥ Pi.single i 1 = u := by
  refine ⟨1 + vecMulVec (u - Pi.single i 1) (Pi.single i 1), ?_, ?_⟩
  · rw [det_one_add_vecMulVec']
    simp [hi]
  · rw [one_add_vecMulVec_mulVec]; simp

/-- `E e_i = e_i` and `v E = t e_j` for an invertible `E` -/
lemma kill_mat (v : Fin n → K) (i j : Fin n) (t : K) (hj : v j ≠ 0) (ht : t ≠ 0)
    (hi : (if i = j then t else 0) = v i) :
    ∃ E : Matrix (Fin n) (Fin n) K, IsUnit E.det ∧ E *ᵥ Pi.single i 1 = Pi.single i 1 ∧
      v ᵥ* E = t • Pi.single j 1 := by
  refine ⟨1 + vecMulVec (Pi.single j 1) (fun l => ((if l = j then t else 0) - v l) / v j), ?_, ?_, ?_⟩
  · rw [det_one_add_vecMulVec']
    simp only [dotProduct_single, Pi.single_apply, if_true, mul_one]
    have : 1 + (t - v j) / v j = t / v j := by field_simp; ring
    rw [isUnit_iff_ne_zero]; simpa [this] using ⟨ht, hj⟩
  · rw [one_add_vecMulVec_mulVec]
    simp [hi]
  · rw [vecMul_one_add_vecMulVec]
    ext l
    by_cases hl : l = j
    · subst hl; simp; field_simp; ring
    · simp [hl]; field_simp; ring

/-- common first step: a pivot `R₁` and the row `v' = v R₁` -/
lemma nf_step (u v : Fin n → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ (i : Fin n) (R1 : Matrix (Fin n) (Fin n) K), IsUnit R1.det ∧ R1 *ᵥ Pi.single i 1 = u ∧
      v ᵥ* R1 ≠ 0 ∧ (v ᵥ* R1) i = v ⬝ᵥ u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨R1, hR1, hRe⟩ := pivot_mat u i hi
  refine ⟨i, R1, hR1, hRe, ?_, ?_⟩
  · intro h
    apply hv
    have i1 : R1 * R1⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR1
    calc v = v ᵥ* (R1 * R1⁻¹) := by rw [i1, vecMul_one]
      _ = (v ᵥ* R1) ᵥ* R1⁻¹ := by rw [vecMul_vecMul]
      _ = 0 := by rw [h, zero_vecMul]
  · have := Matrix.dotProduct_mulVec v R1 (Pi.single i 1)
    rw [hRe, dotProduct_single, mul_one] at this
    exact this.symm

lemma nf_zero (u v : Fin n → K) (hu : u ≠ 0) (hv : v ≠ 0) (hc : v ⬝ᵥ u = 0) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ R : Matrix (Fin n) (Fin n) K, IsUnit R.det ∧
      R *ᵥ Pi.single i 1 = u ∧ v ᵥ* R = Pi.single j 1 := by
  obtain ⟨i, R1, hR1, hRe, hv', hvi⟩ := nf_step u v hu hv
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv'
  have hji : i ≠ j := by rintro rfl; apply hj; simp [hvi, hc]
  obtain ⟨E, hE, hEe, hEv⟩ := kill_mat (v ᵥ* R1) i j 1 hj one_ne_zero
    (by rw [if_neg hji, hvi, hc])
  refine ⟨i, j, hji, R1 * E, by rw [det_mul]; exact hR1.mul hE, ?_, ?_⟩
  · rw [← mulVec_mulVec, hEe, hRe]
  · rw [← vecMul_vecMul, hEv, one_smul]

lemma nf_ne (u v : Fin n → K) (hu : u ≠ 0) (hv : v ≠ 0) (hc : v ⬝ᵥ u ≠ 0) :
    ∃ i : Fin n, ∃ R : Matrix (Fin n) (Fin n) K, IsUnit R.det ∧
      R *ᵥ Pi.single i 1 = u ∧ v ᵥ* R = (v ⬝ᵥ u) • Pi.single i 1 := by
  obtain ⟨i, R1, hR1, hRe, hv', hvi⟩ := nf_step u v hu hv
  obtain ⟨E, hE, hEe, hEv⟩ := kill_mat (v ᵥ* R1) i i (v ⬝ᵥ u) (by rw [hvi]; exact hc) hc
    (by rw [if_pos rfl, hvi])
  refine ⟨i, R1 * E, by rw [det_mul]; exact hR1.mul hE, ?_, ?_⟩
  · rw [← mulVec_mulVec, hEe, hRe]
  · rw [← vecMul_vecMul, hEv]

end CFSG.LeanEval.Ore
