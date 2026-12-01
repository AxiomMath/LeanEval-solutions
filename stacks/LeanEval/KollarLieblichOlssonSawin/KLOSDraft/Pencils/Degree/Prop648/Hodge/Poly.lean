module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Roots

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: the abstract polynomial induction

`Ef m a h` with `Ef m (a+1) h = m * Ef m a (h+1) + Ef m a h` and `Ef m 0 h = c h` is a polynomial
in `m` with top coefficients `c (h+a)` and `a * c (h+a-1)`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.P648.Hodge

theorem poly_induction (n : ℕ) (Ef : ℕ → ℕ → ℕ → ℤ) (c : ℕ → ℤ)
    (hrec : ∀ m a h, a + h + 1 ≤ n → Ef m (a + 1) h = m * Ef m a (h + 1) + Ef m a h)
    (h0 : ∀ m h, Ef m 0 h = c h) :
    ∀ a h, a + h ≤ n → ∃ P : ℤ[X], (∀ m : ℕ, Ef m a h = P.eval (m : ℤ)) ∧ P.natDegree ≤ a ∧
      P.coeff a = c (h + a) ∧ ∀ i, i + 1 = a → P.coeff i = a * c (h + i) := by
  intro a
  induction a with
  | zero =>
    intro h _
    refine ⟨C (c h), fun m => by simp [h0], by simp, by simp, fun i hi => by omega⟩
  | succ a ih =>
    intro h hah
    obtain ⟨P1, hP1, hdeg1, hc1, hd1⟩ := ih (h + 1) (by omega)
    obtain ⟨P2, hP2, hdeg2, hc2, hd2⟩ := ih h (by omega)
    have hdeg : (X * P1 + P2).natDegree ≤ a + 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (hdeg2.trans (Nat.le_succ a)))
      exact (natDegree_mul_le).trans (by have := natDegree_X_le (R := ℤ); omega)
    refine ⟨X * P1 + P2, fun m => ?_, hdeg, ?_, ?_⟩
    · rw [hrec m a h (by omega), hP1, hP2]; simp
    · rw [coeff_add, coeff_X_mul, hc1, coeff_eq_zero_of_natDegree_lt (by omega : P2.natDegree < a + 1)]
      have : h + 1 + a = h + (a + 1) := by omega
      rw [this]; simp
    · intro i hi
      have hia : i = a := by omega
      subst hia
      rw [coeff_add, hc2]
      rcases i with _ | i'
      · simp
      · rw [coeff_X_mul, hd1 i' rfl]
        have : h + 1 + i' = h + (i' + 1) := by omega
        rw [this]; push_cast; ring

end KLOS.P648.Hodge

end
