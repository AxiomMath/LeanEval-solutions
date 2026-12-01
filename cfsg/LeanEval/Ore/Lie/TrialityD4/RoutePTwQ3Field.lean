module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Eig
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Char
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Tactic.ComputeDegree

/-!
# ³D₄(3) route P: the splitting field and the diagonalising data

For `M` over a finite `K` (`-1` not a square, `2 ≠ 0`) with `det M = -1` and
`det((M ⊗ M^σ) ⊗ M^{σσ} - 1) ≠ 0` (`Q3FpfM`), and `A = diag(-1,1) M ∈ SL₂(K)`: over a finite
splitting field `L` there are `μ² = -1`, `Qᵢ ∈ SL₂(L)`, `νᵢ` with
`HSL μ · Aᵢ = Qᵢ HSL νᵢ Qᵢ⁻¹` (`Aᵢ = A^{σⁱ}` mapped to `L`) and `FpfTriple (-(μ⁻¹νᵢ))` (`q3_field_data`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open Matrix Polynomial CFSG.LieType.Chevalley
open scoped Kronecker

/-- the fixed-point condition on the matrix (same as the H-cover's `Q3Fpf`) -/
@[expose] def Q3FpfM {K : Type*} [Field K] (σ : K →+* K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ((M ⊗ₖ M.map σ) ⊗ₖ ((M.map σ).map σ) - 1).det ≠ 0

variable {L : Type} [Field L]

/-- one index: diagonalise `HSL μ · B` where `B = diag(-1,1) N` -/
theorem step_diag {μ : Lˣ} (hμ : μ * μ = -1) {B : Matrix.SpecialLinearGroup (Fin 2) L}
    {N : Matrix (Fin 2) (Fin 2) L} (hB : (B : Matrix (Fin 2) (Fin 2) L) = !![-1, 0; 0, 1] * N)
    (hdet : N.det = -1) {a : L} (ha : a ^ 2 - N.trace * a - 1 = 0) (ha2 : a ^ 2 ≠ -1) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) L) (ν : Lˣ),
      HSL μ * B = Q * HSL ν * Q⁻¹ ∧ (((-(μ⁻¹ * ν) : Lˣ)) : L) = a ∧
      N * (Q : Matrix (Fin 2) (Fin 2) L) = Q * diagonal ![a, -a⁻¹] := by
  obtain ⟨Q, hQ, hNQ⟩ := eig_conj N hdet ha ha2
  have ha0 : a ≠ 0 := by
    rintro rfl; exact one_ne_zero (by linear_combination -ha : (1 : L) = 0)
  have hm : ((μ : L)) * μ = -1 := by
    have := congrArg (fun u : Lˣ => (u : L)) hμ; simpa using this
  have hm0 : (μ : L) ≠ 0 := μ.ne_zero
  have hmi : ((μ⁻¹ : Lˣ) : L) = -μ := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hm)
  set ν : Lˣ := -μ * Units.mk0 a ha0
  set Q' : Matrix.SpecialLinearGroup (Fin 2) L := ⟨Q, hQ⟩
  refine ⟨Q', ν, ?_, ?_, ?_⟩
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, hB]
    change ((HSL μ : Matrix.SpecialLinearGroup (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *
      (!![-1, 0; 0, 1] * N) * Q = Q * ((HSL ν : Matrix.SpecialLinearGroup (Fin 2) L) :
        Matrix (Fin 2) (Fin 2) L)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hNQ, coe_HSL, coe_HSL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, ν, hmi] <;>
      field_simp <;> ring_nf
  · simp only [ν, Units.val_neg, Units.val_mul, Units.val_mk0, hmi]
    linear_combination (-a) * hm
  · change N * Q = Q * _
    rw [hNQ]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem quad_root {K : Type} [Field K] {p q : K[X]} (hp : p ≠ 0) (hq : q.degree = 2) (hd : q ∣ p) :
    ∃ a : p.SplittingField, eval a (q.map (algebraMap K p.SplittingField)) = 0 := by
  have hs : (q.map (algebraMap K p.SplittingField)).Splits :=
    Polynomial.Splits.of_dvd (SplittingField.splits p) (Polynomial.map_ne_zero hp)
      (Polynomial.map_dvd _ hd)
  exact hs.exists_eval_eq_zero (by rw [degree_map, hq]; exact two_ne_zero)

theorem map_kron3 {K : Type} [Field K] (f : K →+* L) (A B C : Matrix (Fin 2) (Fin 2) K) :
    (((A ⊗ₖ B) ⊗ₖ C) - 1).map f = ((A.map f ⊗ₖ B.map f) ⊗ₖ C.map f) - 1 := by
  ext x y
  by_cases h : x = y <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]

theorem sq_ne_neg_one {K : Type} [Field K] (f : K →+* L) (hneg : ¬ IsSquare (-1 : K))
    (h2 : (2 : K) ≠ 0) {t : K} {a : L} (ha : a ^ 2 - f t * a - 1 = 0) : a ^ 2 ≠ -1 := by
  intro h
  have h4 : f (t ^ 2 + 4) = 0 := by
    have e1 : f t * a = -2 := by linear_combination -ha + h
    have e2 : (f t) ^ 2 * a ^ 2 = 4 := by linear_combination (f t * a - 2) * e1
    rw [h] at e2
    simp only [map_add, map_pow, map_ofNat]
    linear_combination -e2
  have h4' : t ^ 2 + 4 = 0 := (map_eq_zero f).1 h4
  exact hneg ⟨t / 2, by field_simp; linear_combination -h4'⟩

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
