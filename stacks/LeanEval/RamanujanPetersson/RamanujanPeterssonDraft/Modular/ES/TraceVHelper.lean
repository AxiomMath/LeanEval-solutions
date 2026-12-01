module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Action
public import Mathlib.LinearAlgebra.Trace

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for the trace of `polyAct` on `V10`
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial Finset

lemma polyAct_X_pow (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    polyAct M (X ^ i) = (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
      (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i) := by
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma coeff_lin_pow (a b : ℂ) (m k : ℕ) :
    ((C a * X + C b) ^ m).coeff k = a ^ k * b ^ (m - k) * (m.choose k : ℂ) := by
  rw [add_pow, finset_sum_coeff]
  have h : ∀ x ∈ Finset.range (m + 1), ((C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X])).coeff k
      = if x = k then a ^ k * b ^ (m - k) * (m.choose k : ℂ) else 0 := by
    intro x _
    have : (C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X]) =
        C (a ^ x * b ^ (m - x) * (m.choose x : ℂ)) * X ^ x := by
      simp only [mul_pow, ← C_pow, map_mul, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow]
    by_cases hx : k = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

lemma coeff_diag (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    (polyAct M (X ^ i)).coeff i =
      ∑ x ∈ Finset.range (i + 1), (M 0 0 : ℂ) ^ x * (M 0 1 : ℂ) ^ (i - x) * (i.choose x : ℂ) *
        ((M 1 0 : ℂ) ^ (i - x) * (M 1 1 : ℂ) ^ (10 - i - (i - x)) *
          ((10 - i).choose (i - x) : ℂ)) := by
  rw [polyAct_X_pow M i hi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [coeff_lin_pow]

lemma trace_sum_eq (a b c d : ℤ) :
    ∑ i ∈ Finset.range 11, ∑ x ∈ Finset.range (i + 1), (a : ℂ) ^ x * (b : ℂ) ^ (i - x) * (i.choose x : ℂ) *
        ((c : ℂ) ^ (i - x) * (d : ℂ) ^ (10 - i - (i - x)) * ((10 - i).choose (i - x) : ℂ)) =
      (symTrace 10 (a + d) (a * d - b * c) : ℂ) := by
  simp [Finset.sum_range_succ, Nat.choose, symTrace]
  ring

/-- The basis `1, X, …, X^10` of `V10`. -/
noncomputable def V10basis : Module.Basis (Fin 11) ℂ (degreeLT ℂ 11) :=
  (Pi.basisFun ℂ (Fin 11)).map (Polynomial.degreeLTEquiv ℂ 11).symm

lemma V10basis_coe (i : Fin 11) : (V10basis i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [V10basis, Module.Basis.map_apply]
  show (∑ j : Fin 11, monomial (j : ℕ) (Pi.basisFun ℂ (Fin 11) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]

lemma V10basis_repr (p : degreeLT ℂ 11) (i : Fin 11) :
    V10basis.repr p i = (p : ℂ[X]).coeff i := by
  simp [V10basis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]

theorem trace_polyAct_aux (M : Mat2) (h : ∀ P, P ∈ degreeLT ℂ 11 → polyAct M P ∈ degreeLT ℂ 11) :
    LinearMap.trace ℂ (degreeLT ℂ 11) ((polyAct M).restrict h) =
      ∑ i : Fin 11, (polyAct M (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ V10basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, V10basis_repr]
  simp [V10basis_coe]

theorem trace_polyAct_eq (M : Mat2) (h : ∀ P, P ∈ V10 → polyAct M P ∈ V10) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict h) =
      (symTrace 10 M.trace M.det : ℂ) := by
  have := trace_polyAct_aux M h
  refine this.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (polyAct M (X ^ i)).coeff i) 11]
  rw [Finset.sum_congr rfl fun i hi => coeff_diag M i (by have := Finset.mem_range.1 hi; omega)]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  exact trace_sum_eq _ _ _ _

end RamanujanPetersson
