module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# ³D₄(3) route P: `2 × 2` diagonalisation and the Kronecker fixed-point condition

* `eig_conj`: `N` with `det N = -1` and a root `a` of `X² - tr N X - 1`, `a² ≠ -1`, satisfies
  `N Q = Q diag(a, -a⁻¹)` for some `Q` of determinant `1`.
* `kron_fpf`: if `Nᵢ Qᵢ = Qᵢ diag(dᵢ)` (`det Qᵢ = 1`) and `det((N₀ ⊗ N₁) ⊗ N₃ - 1) ≠ 0`, then no
  product `d₀ i · d₁ j · d₃ k` is `1`.
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open Matrix
open scoped Kronecker

variable {L : Type} [Field L]

theorem eig_comp (M : Matrix (Fin 2) (Fin 2) L) (c : L) (v : Fin 2 → L)
    (hv : (M - c • (1 : Matrix (Fin 2) (Fin 2) L)) *ᵥ v = 0) :
    M 0 0 * v 0 + M 0 1 * v 1 = c * v 0 ∧ M 1 0 * v 0 + M 1 1 * v 1 = c * v 1 := by
  constructor
  · have h := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] at h
    linear_combination h
  · have h := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] at h
    linear_combination h

theorem conj_diag_of_eig (M : Matrix (Fin 2) (Fin 2) L) {a b : L} (hab : a ≠ b)
    (ha : (M - a • (1 : Matrix (Fin 2) (Fin 2) L)).det = 0)
    (hb : (M - b • (1 : Matrix (Fin 2) (Fin 2) L)).det = 0) :
    ∃ Q : Matrix (Fin 2) (Fin 2) L, Q.det = 1 ∧ M * Q = Q * !![a, 0; 0, b] := by
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hb
  obtain ⟨Ex0, Ex1⟩ := eig_comp M a x hx
  obtain ⟨Ey0, Ey1⟩ := eig_comp M b y hy
  have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hcon
    simp only [not_or, ne_eq, not_not] at hcon
    apply hx0
    funext i
    fin_cases i <;> simp [hcon.1, hcon.2]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hδ : x 0 * y 1 - y 0 * x 1 ≠ 0 := by
    intro hδ
    have G00 : x 0 * (b - a) * y 0 = 0 := by
      linear_combination M 0 1 * hδ - x 0 * Ey0 + y 0 * Ex0
    have G01 : x 0 * (b - a) * y 1 = 0 := by
      linear_combination (M 1 1 - a) * hδ - x 0 * Ey1 + y 0 * Ex1
    have G10 : x 1 * (b - a) * y 0 = 0 := by
      linear_combination (-(M 0 0 - a)) * hδ - x 1 * Ey0 + y 1 * Ex0
    have G11 : x 1 * (b - a) * y 1 = 0 := by
      linear_combination (-(M 1 0)) * hδ - x 1 * Ey1 + y 1 * Ex1
    have hy' : y 0 = 0 ∧ y 1 = 0 := by
      rcases hxne with h | h
      · exact ⟨(mul_eq_zero.mp G00).resolve_left (mul_ne_zero h hba),
          (mul_eq_zero.mp G01).resolve_left (mul_ne_zero h hba)⟩
      · exact ⟨(mul_eq_zero.mp G10).resolve_left (mul_ne_zero h hba),
          (mul_eq_zero.mp G11).resolve_left (mul_ne_zero h hba)⟩
    apply hy0
    funext i
    fin_cases i <;> simp [hy'.1, hy'.2]
  have hdetQ : (x 0 * y 1 - y 0 * x 1)⁻¹ * (x 0 * y 1 - y 0 * x 1) = 1 :=
    inv_mul_cancel₀ hδ
  refine ⟨!![(x 0 * y 1 - y 0 * x 1)⁻¹ * x 0, y 0; (x 0 * y 1 - y 0 * x 1)⁻¹ * x 1, y 1],
    ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hdetQ
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (x 0 * y 1 - y 0 * x 1)⁻¹ * Ex0
    · linear_combination Ey0
    · linear_combination (x 0 * y 1 - y 0 * x 1)⁻¹ * Ex1
    · linear_combination Ey1

theorem det_sub_smul (N : Matrix (Fin 2) (Fin 2) L) (c : L) :
    (N - c • (1 : Matrix (Fin 2) (Fin 2) L)).det = c ^ 2 - N.trace * c + N.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  ring

/-- **Diagonalisation** of a determinant `-1` matrix with a root of its characteristic polynomial -/
theorem eig_conj (N : Matrix (Fin 2) (Fin 2) L) (hdet : N.det = -1) {a : L}
    (ha : a ^ 2 - N.trace * a - 1 = 0) (ha2 : a ^ 2 ≠ -1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) L, Q.det = 1 ∧ N * Q = Q * !![a, 0; 0, -a⁻¹] := by
  have ha0 : a ≠ 0 := by
    rintro rfl; exact one_ne_zero (by linear_combination -ha : (1 : L) = 0)
  refine conj_diag_of_eig N (fun h => ha2 ?_) ?_ ?_
  · have : a * a = -1 := by
      have := congrArg (· * a) h
      simp only [neg_mul, inv_mul_cancel₀ ha0] at this
      exact this
    linear_combination this
  · rw [det_sub_smul, hdet]; linear_combination ha
  · rw [det_sub_smul, hdet]
    field_simp
    linear_combination (-1 : L) * ha

theorem kron_fpf {N0 N1 N3 Q0 Q1 Q3 : Matrix (Fin 2) (Fin 2) L} {d0 d1 d3 : Fin 2 → L}
    (hQ0 : Q0.det = 1) (hQ1 : Q1.det = 1) (hQ3 : Q3.det = 1)
    (h0 : N0 * Q0 = Q0 * diagonal d0) (h1 : N1 * Q1 = Q1 * diagonal d1)
    (h3 : N3 * Q3 = Q3 * diagonal d3) (hdet : ((N0 ⊗ₖ N1) ⊗ₖ N3 - 1).det ≠ 0) :
    ∀ i j k, d0 i * d1 j * d3 k ≠ 1 := by
  set Qk := (Q0 ⊗ₖ Q1) ⊗ₖ Q3
  have hconj : ((N0 ⊗ₖ N1) ⊗ₖ N3 - 1) * Qk =
      Qk * (diagonal (fun x : (Fin 2 × Fin 2) × Fin 2 => d0 x.1.1 * d1 x.1.2 * d3 x.2) - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h0, h1, h3,
      mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal]
  have hQk : Qk.det = 1 := by
    simp only [Qk, det_kronecker, hQ0, hQ1, hQ3, one_pow, mul_one]
  have hd := congrArg Matrix.det hconj
  have hD : (diagonal (fun x : (Fin 2 × Fin 2) × Fin 2 => d0 x.1.1 * d1 x.1.2 * d3 x.2) - 1 :
      Matrix _ _ L) = diagonal (fun x => d0 x.1.1 * d1 x.1.2 * d3 x.2 - 1) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [det_mul, det_mul, hQk, mul_one, one_mul, hD, det_diagonal] at hd
  rw [hd] at hdet
  intro i j k h
  apply hdet
  refine Finset.prod_eq_zero (i := ((i, j), k)) (Finset.mem_univ _) ?_
  simp [h]

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
