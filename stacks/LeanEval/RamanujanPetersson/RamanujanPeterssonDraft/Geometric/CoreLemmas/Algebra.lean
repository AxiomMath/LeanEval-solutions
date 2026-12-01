module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

/-!
# Algebra for G-CORE

* `exists_factor_quadratic`: a monic quadratic over `ℂ` splits.
* `norm_sq_eq_of_hasse`: Hasse bound ⇒ the roots of `X² - aX + q` have `‖α‖² = q`.
* `map_trace_eq_sum_of_charpoly`: trace read through `φ` is the sum of the roots.
-/

@[expose] public section

open Polynomial

namespace RamanujanPetersson

/-- A complex monic quadratic `X² - C s X + C q` factors as `(X - α)(X - β)`. -/
theorem exists_factor_quadratic (s q : ℂ) :
    ∃ α β : ℂ, α + β = s ∧ α * β = q ∧ (Polynomial.X ^ 2 - C s * Polynomial.X + C q : ℂ[X]) =
      (Polynomial.X - C α) * (Polynomial.X - C β) := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * q) (n := 2) (by norm_num)
  refine ⟨(s + δ) / 2, (s - δ) / 2, ?_, ?_, ?_⟩
  · ring
  · linear_combination (-1 / 4 : ℂ) * hδ
  have hsum : (s + δ) / 2 + (s - δ) / 2 = s := by ring
  have hprod : (s + δ) / 2 * ((s - δ) / 2) = q := by linear_combination (-1 / 4 : ℂ) * hδ
  calc (Polynomial.X ^ 2 - C s * Polynomial.X + C q : ℂ[X])
      = Polynomial.X ^ 2 - C ((s + δ) / 2 + (s - δ) / 2) * Polynomial.X
          + C ((s + δ) / 2 * ((s - δ) / 2)) := by rw [hsum, hprod]
    _ = _ := by simp only [map_add, map_mul]; ring

/-- If `α + β = a`, `α β = q` with `a, q` real and `a² ≤ 4q`, then `‖α‖² = q`. -/
theorem norm_sq_eq_of_hasse (α β : ℂ) (a q : ℝ) (hs : α + β = a) (hp : α * β = q)
    (h : a ^ 2 ≤ 4 * q) : ‖α‖ ^ 2 = q := by
  have hβ : β = a - α := by rw [← hs]; ring
  subst hβ
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp [Complex.mul_re, Complex.mul_im, sq] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  by_cases hy : α.im = 0
  · rw [hy] at hre ⊢
    nlinarith [sq_nonneg (2 * α.re - a)]
  · have : a - 2 * α.re = 0 := by
      apply mul_left_cancel₀ hy
      nlinarith
    have ha : a = 2 * α.re := by linarith
    subst ha
    nlinarith

/-- The trace of a matrix whose characteristic polynomial, read through `φ`, is a product of linear
factors, is the sum of the roots. -/
theorem map_trace_eq_sum_of_charpoly {K : Type*} [Field K] (φ : K →+* ℂ) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (f : ℕ → ℂ)
    (h : A.charpoly.map φ = ∏ i ∈ Finset.range (n + 1), (Polynomial.X - C (f i))) :
    φ A.trace = ∑ i ∈ Finset.range (n + 1), f i := by
  have h2 := congrArg (fun P => P.nextCoeff) h
  rw [Polynomial.prod_X_sub_C_nextCoeff, Polynomial.nextCoeff_map_eq] at h2
  have hdeg : A.charpoly.natDegree = n + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.trace_eq_neg_charpoly_coeff, map_neg]
  rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg] at h2
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at h2
  linear_combination (-1 : ℂ) * h2
