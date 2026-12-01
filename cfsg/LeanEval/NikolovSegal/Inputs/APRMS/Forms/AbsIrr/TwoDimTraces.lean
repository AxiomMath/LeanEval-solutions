module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.Defs

/-! # Traces of elements of small order in `SL_2(F)` -/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {F : Type} [Field F]

/-- Cayley–Hamilton for `2 × 2` matrices of determinant `1`. -/
theorem sq_eq_of_det_one {X : Matrix (Fin 2) (Fin 2) F} (h : det X = 1) :
    X ^ 2 = trace X • X - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [sq, mul_apply, trace_fin_two, det_fin_two] at h ⊢
    first | ring1 | linear_combination (-1 : F) * h | linear_combination h

theorem pow_three_eq {X : Matrix (Fin 2) (Fin 2) F} (h : det X = 1) :
    X ^ 3 = (trace X ^ 2 - 1) • X - trace X • 1 := by
  have h2 := sq_eq_of_det_one h
  rw [pow_succ', h2, mul_sub, mul_smul_comm, mul_one, ← sq, h2]
  module

theorem pow_four_eq {X : Matrix (Fin 2) (Fin 2) F} (h : det X = 1) :
    X ^ 4 = (trace X ^ 3 - 2 * trace X) • X - (trace X ^ 2 - 1) • 1 := by
  have h2 := sq_eq_of_det_one h
  have h3 := pow_three_eq h
  rw [pow_succ', h3, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← sq, h2]
  module

theorem pow_five_eq {X : Matrix (Fin 2) (Fin 2) F} (h : det X = 1) :
    X ^ 5 = (trace X ^ 4 - 3 * trace X ^ 2 + 1) • X - (trace X ^ 3 - 2 * trace X) • 1 := by
  have h2 := sq_eq_of_det_one h
  have h4 := pow_four_eq h
  rw [pow_succ', h4, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← sq, h2]
  module

private theorem coef_zero {X : Matrix (Fin 2) (Fin 2) F} (hX : ∀ s : F, X ≠ s • 1) {x y : F}
    (h : x • X = y • 1) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨rfl, ?_⟩
    have := congrFun (congrFun h 0) 0
    simpa using this.symm
  · exact absurd (by rw [← one_smul F X, ← inv_mul_cancel₀ hx, mul_smul, h, smul_smul]) (hX _)

private theorem sq_eq_one_of_scalar {X : Matrix (Fin 2) (Fin 2) F} (h : det X = 1) {s : F}
    (hs : X = s • 1) : X ^ 2 = 1 := by
  subst hs
  simp [det_fin_two] at h
  rcases h with rfl | rfl <;> simp [sq]

/-- An element of order dividing `4` and not of order dividing `2` in `SL_2(F)` has trace `0`. -/
theorem trace_eq_zero_of_pow_four {A : Matrix (Fin 2) (Fin 2) F} (h : det A = 1) (h4 : A ^ 4 = 1)
    (h2 : A ^ 2 ≠ 1) : trace A = 0 := by
  by_cases hs : ∃ s : F, A = s • 1
  · obtain ⟨s, hs⟩ := hs
    exact absurd (sq_eq_one_of_scalar h hs) h2
  · push Not at hs
    rw [pow_four_eq h] at h4
    have := coef_zero hs (x := trace A ^ 3 - 2 * trace A) (y := trace A ^ 2) (by
      rw [← sub_eq_zero] at h4 ⊢
      rw [← h4]; module)
    simpa using this.2

/-- An element of order `3` in `SL_2(F)` has trace `-1`. -/
theorem trace_eq_neg_one_of_pow_three {B : Matrix (Fin 2) (Fin 2) F} (h : det B = 1)
    (h3 : B ^ 3 = 1) (h1 : B ≠ 1) : trace B = -1 := by
  by_cases hs : ∃ s : F, B = s • 1
  · obtain ⟨s, hs⟩ := hs
    have := sq_eq_one_of_scalar h hs
    exfalso; apply h1
    rw [← h3, pow_succ, this, one_mul]
  · push Not at hs
    rw [pow_three_eq h] at h3
    have := coef_zero hs (x := trace B ^ 2 - 1) (y := trace B + 1) (by
      rw [← sub_eq_zero] at h3 ⊢
      rw [← h3]; module)
    linear_combination this.2

/-- An element of order `5` in `SL_2(F)` has trace a root of `t² + t - 1`. -/
theorem trace_sq_add_of_pow_five {C : Matrix (Fin 2) (Fin 2) F} (h : det C = 1)
    (h5 : C ^ 5 = 1) (h1 : C ≠ 1) : trace C ^ 2 + trace C - 1 = 0 := by
  by_cases hs : ∃ s : F, C = s • 1
  · obtain ⟨s, hs⟩ := hs
    have := sq_eq_one_of_scalar h hs
    exfalso; apply h1
    rw [← h5, show 5 = 2 * 2 + 1 by rfl, pow_succ, pow_mul, this]; simp
  · push Not at hs
    rw [pow_five_eq h] at h5
    have := coef_zero hs (x := trace C ^ 4 - 3 * trace C ^ 2 + 1)
      (y := trace C ^ 3 - 2 * trace C + 1) (by
      rw [← sub_eq_zero] at h5 ⊢
      rw [← h5]; module)
    obtain ⟨e1, e2⟩ := this
    by_contra hne
    have h3 : trace C ^ 2 - trace C - 1 = 0 := by
      have : (trace C ^ 2 + trace C - 1) * (trace C ^ 2 - trace C - 1) = 0 := by
        linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left hne
    have h4 : (trace C - 1) * (trace C ^ 2 + trace C - 1) = 0 := by linear_combination e2
    have h5 : trace C = 1 := by
      have := (mul_eq_zero.1 h4).resolve_right hne
      linear_combination this
    rw [h5] at h3
    norm_num at h3

end NikolovSegal.MS.Forms.AbsIrr
