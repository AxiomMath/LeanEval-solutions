module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# `SL₃`: elements with characteristic polynomial `t³ - 1` are conjugate to `diag(1, ω, ω²)`

For a field `F` containing a primitive cube root `ω` (`ω² + ω + 1 = 0`, `3 ≠ 0`), every `X ∈ SL₃(F)`
with `trace X = 0` and `m₂ X = 0` (sum of the principal `2×2` minors) has the three distinct
eigenvalues `1, ω, ω²`, hence `X = P · diag(1, ω, ω²) · P⁻¹` with `P ∈ SL₃(F)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- the sum of the principal `2×2` minors -/
@[expose] def m2 (X : Matrix (Fin 3) (Fin 3) F) : F :=
  X 0 0 * X 1 1 - X 0 1 * X 1 0 + (X 0 0 * X 2 2 - X 0 2 * X 2 0) + (X 1 1 * X 2 2 - X 1 2 * X 2 1)

theorem det_sub_smul_one (X : Matrix (Fin 3) (Fin 3) F) (l : F) :
    (l • (1 : Matrix (Fin 3) (Fin 3) F) - X).det = l ^ 3 - X.trace * l ^ 2 + m2 X * l - X.det := by
  simp [Matrix.det_fin_three, Matrix.trace_fin_three, m2, Matrix.one_apply]
  ring

/-- the diagonal matrix `diag(1, ω, ω²)` -/
@[expose] def cubeDiag (ω : F) : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, ω, ω ^ 2]

theorem det_cubeDiag {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (cubeDiag ω).det = 1 := by
  rw [cubeDiag, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]
  linear_combination ω * hω - hω

theorem exists_eigvec (X : Matrix (Fin 3) (Fin 3) F) (hX : X.det = 1) (htr : X.trace = 0)
    (hm2 : m2 X = 0) (l : F) (hl : l ^ 3 = 1) : ∃ v : Fin 3 → F, v ≠ 0 ∧ X *ᵥ v = l • v := by
  have hd : (l • (1 : Matrix (Fin 3) (Fin 3) F) - X).det = 0 := by
    rw [det_sub_smul_one, hX, htr, hm2, hl]; ring
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact hv0.symm

theorem vandermonde_zero {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : F) ≠ 0) {a b c : F}
    (E0 : a + b + c = 0) (E1 : a + ω * b + ω ^ 2 * c = 0)
    (E2 : a + ω ^ 2 * b + (ω ^ 2) ^ 2 * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : 3 * a = 0 := by
    linear_combination E0 + E1 + E2 - (b + c * ω ^ 2 - c * ω + c) * hω
  have hb : 3 * b = 0 := by
    linear_combination E0 + ω ^ 2 * E1 + ω * E2 -
      (a + 2 * b * ω - 2 * b + c * ω ^ 3 - c * ω + c) * hω
  have hc : 3 * c = 0 := by
    linear_combination E0 + ω * E1 + ω ^ 2 * E2 -
      (a + b * ω ^ 2 - b * ω + b + c * ω ^ 4 - c * ω ^ 3 + 2 * c * ω - 2 * c) * hω
  exact ⟨(mul_eq_zero.1 ha).resolve_left h3, (mul_eq_zero.1 hb).resolve_left h3,
    (mul_eq_zero.1 hc).resolve_left h3⟩

/-- **`X ∈ SL₃(F)` with char poly `t³ - 1` is conjugate to `diag(1, ω, ω²)`** (as `X P = P D`). -/
theorem exists_conj_cubeDiag {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : F) ≠ 0)
    (X : SL(3, F)) (htr : (X : Matrix (Fin 3) (Fin 3) F).trace = 0)
    (hm2 : m2 (X : Matrix (Fin 3) (Fin 3) F) = 0) :
    ∃ P : SL(3, F), (X : Matrix (Fin 3) (Fin 3) F) * P =
      P * (⟨cubeDiag ω, det_cubeDiag hω⟩ : SL(3, F)) := by
  have hXd : (X : Matrix (Fin 3) (Fin 3) F).det = 1 := X.2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  obtain ⟨v1, hv1, e1⟩ := exists_eigvec (X : Matrix (Fin 3) (Fin 3) F) hXd htr hm2 1 (by norm_num)
  obtain ⟨v2, hv2, e2⟩ := exists_eigvec (X : Matrix (Fin 3) (Fin 3) F) hXd htr hm2 ω hω3
  obtain ⟨v3, hv3, e3⟩ := exists_eigvec (X : Matrix (Fin 3) (Fin 3) F) hXd htr hm2 (ω ^ 2)
    (by calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hω3]; norm_num)
  let Pm : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => ![v1, v2, v3] j i
  have hXP : (X : Matrix (Fin 3) (Fin 3) F) * Pm = Pm * cubeDiag ω := by
    ext i j
    fin_cases j
    · have := congrFun e1 i
      simpa [Pm, cubeDiag, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.diagonal_apply, mul_comm] using this
    · have := congrFun e2 i
      simpa [Pm, cubeDiag, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.diagonal_apply, mul_comm] using this
    · have := congrFun e3 i
      simpa [Pm, cubeDiag, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.diagonal_apply, mul_comm] using this
  have hdet : Pm.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hPw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hstep : ∀ u : Fin 3 → F, Pm *ᵥ u = 0 → Pm *ᵥ (cubeDiag ω *ᵥ u) = 0 := by
      intro u hu
      rw [Matrix.mulVec_mulVec, ← hXP, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    have h1 := hstep w hPw
    have h2 := hstep _ h1
    have comp : ∀ (u : Fin 3 → F) (i : Fin 3), (Pm *ᵥ u) i = v1 i * u 0 + v2 i * u 1 + v3 i * u 2 := by
      intro u i
      simp [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have dm : cubeDiag ω *ᵥ w = ![w 0, ω * w 1, ω ^ 2 * w 2] := by
      ext i; fin_cases i <;> simp [cubeDiag, Matrix.mulVec_diagonal]
    have dm2 : cubeDiag ω *ᵥ (cubeDiag ω *ᵥ w) =
        ![w 0, ω * (ω * w 1), ω ^ 2 * (ω ^ 2 * w 2)] := by
      rw [dm]; ext i; fin_cases i <;> simp [cubeDiag, Matrix.mulVec_diagonal]
    have key : ∀ i, v1 i * w 0 = 0 ∧ v2 i * w 1 = 0 ∧ v3 i * w 2 = 0 := by
      intro i
      have E0 := congrFun hPw i
      have E1 := congrFun h1 i
      have E2 := congrFun h2 i
      rw [comp] at E0 E1 E2
      rw [dm] at E1
      rw [dm2] at E2
      simp at E0 E1 E2
      exact vandermonde_zero hω h3 (a := v1 i * w 0) (b := v2 i * w 1) (c := v3 i * w 2)
        (by linear_combination E0) (by linear_combination E1)
        (by linear_combination E2)
    have hw0 : w 0 = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv1
      exact (mul_eq_zero.1 (key i).1).resolve_left hi
    have hw1 : w 1 = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv2
      exact (mul_eq_zero.1 (key i).2.1).resolve_left hi
    have hw2 : w 2 = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv3
      exact (mul_eq_zero.1 (key i).2.2).resolve_left hi
    apply hw
    ext i; fin_cases i <;> simp [hw0, hw1, hw2]
  set d : F := Pm.det with hd
  let Δ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 1, d⁻¹]
  have hΔ : Δ.det = d⁻¹ := by simp [Δ, Matrix.det_diagonal, Fin.prod_univ_three]
  have hP'det : (Pm * Δ).det = 1 := by
    rw [Matrix.det_mul, hΔ, ← hd, mul_inv_cancel₀ hdet]
  refine ⟨⟨Pm * Δ, hP'det⟩, ?_⟩
  change (X : Matrix (Fin 3) (Fin 3) F) * (Pm * Δ) = Pm * Δ * cubeDiag ω
  rw [← Matrix.mul_assoc, hXP, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp only [cubeDiag, Δ, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> simp [mul_comm]

end CFSG.LeanEval.Ore.TwistedE6Core
