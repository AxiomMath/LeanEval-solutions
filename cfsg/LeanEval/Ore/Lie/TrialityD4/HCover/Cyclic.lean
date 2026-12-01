module

public import LeanEval.Ore.Lie.TrialityD4.HCover.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Group.Even

/-!
# Non-scalar `SL₂` elements are cyclic

A non-scalar element of `SL₂(F)` is conjugate to the companion matrix of its trace (`exists_cyclic`).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.HCover

open Matrix

variable {F : Type*} [Field F]

/-- A non-scalar element of `SL₂(F)` is conjugate to the companion matrix of its trace. -/
theorem exists_cyclic (ℓ : Matrix (Fin 2) (Fin 2) F) (hdet : ℓ.det = 1) (h1 : ℓ ≠ 1)
    (h2 : ℓ ≠ -1) : ∃ P : Matrix (Fin 2) (Fin 2) F, IsUnit P.det ∧ ℓ * P = P * comp ℓ.trace := by
  rw [Matrix.eta_fin_two ℓ] at hdet h1 h2 ⊢
  generalize ℓ 0 0 = a, ℓ 0 1 = b, ℓ 1 0 = c, ℓ 1 1 = d at *
  rw [Matrix.det_fin_two_of] at hdet
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · subst hc hb
      have had : a * d = 1 := by linear_combination hdet
      have hne : d - a ≠ 0 := by
        intro h
        have hda : d = a := by linear_combination h
        subst hda
        rcases mul_self_eq_one_iff.1 had with h | h
        · exact h1 (by rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp)
        · exact h2 (by rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp)
      refine ⟨!![1, a; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.2 (by simpa using hne)
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [comp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
          first | ring1 | linear_combination had | linear_combination (-1 : F) * had
    · subst hc
      have had : a * d = 1 := by linear_combination hdet
      refine ⟨!![0, b; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.2 (by simpa using hb)
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [comp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
          first | ring1 | linear_combination had | linear_combination (-1 : F) * had
  · refine ⟨!![1, a; 0, c], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.2 (by simpa using hc)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [comp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
        first | ring1 | linear_combination hdet | linear_combination (-1 : F) * hdet

end CFSG.LeanEval.Ore.HCover
