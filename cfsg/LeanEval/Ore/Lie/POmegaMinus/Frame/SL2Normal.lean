module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Non-scalar elements of `SL₂(L)` are conjugate to `N⁻(s) · N⁺(t) = [[1,t],[s,1+st]]`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {L : Type} [Field L]

/-- `[[1,t],[s,1+st]]` -/
@[expose] def lowUp (s t : L) : Matrix (Fin 2) (Fin 2) L := !![1, t; s, 1 + s * t]

theorem exists_good_vec (a b c d : L) (hdet : a * d - b * c = 1) (hns : ¬(b = 0 ∧ c = 0 ∧ a = d)) :
    ∃ v0 v1 : L, c * v0 ^ 2 + (d - a) * v0 * v1 - b * v1 ^ 2 ≠ 0 := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have hne : a ≠ d := fun h => hns ⟨hb, hc, h⟩
      refine ⟨1, 1, ?_⟩
      simp [hb, hc]
      exact sub_ne_zero.2 (Ne.symm hne)
    · exact ⟨0, 1, by simp [hb]⟩
  · exact ⟨1, 0, by simp [hc]⟩

/-- Conjugation to the normal form. -/
theorem exists_conj_lowUp (A : SpecialLinearGroup (Fin 2) L)
    (hns : ¬((A : Matrix (Fin 2) (Fin 2) L) 0 1 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) L) 0 0 = (A : Matrix (Fin 2) (Fin 2) L) 1 1)) :
    ∃ (X : SpecialLinearGroup (Fin 2) L) (s t : L),
      (A : Matrix (Fin 2) (Fin 2) L) * (X : Matrix (Fin 2) (Fin 2) L) =
        (X : Matrix (Fin 2) (Fin 2) L) * lowUp s t := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) L).det = 1 := A.2
  set a := (A : Matrix (Fin 2) (Fin 2) L) 0 0 with ha
  set b := (A : Matrix (Fin 2) (Fin 2) L) 0 1 with hb
  set c := (A : Matrix (Fin 2) (Fin 2) L) 1 0 with hc
  set d := (A : Matrix (Fin 2) (Fin 2) L) 1 1 with hd
  have hdet' : a * d - b * c = 1 := by rw [Matrix.det_fin_two] at hdet; exact hdet
  obtain ⟨v0, v1, hΔ⟩ := exists_good_vec a b c d hdet' hns
  set Δ := c * v0 ^ 2 + (d - a) * v0 * v1 - b * v1 ^ 2 with hΔdef
  -- w = A v
  set w0 := a * v0 + b * v1 with hw0
  set w1 := c * v0 + d * v1 with hw1
  have hdetP : v0 * ((w1 - v1) / Δ) - v1 * ((w0 - v0) / Δ) = 1 := by
    field_simp
    rw [hΔdef, hw0, hw1]; ring
  let X : SpecialLinearGroup (Fin 2) L := ⟨!![v0, (w0 - v0) / Δ; v1, (w1 - v1) / Δ],
    (by
      rw [Matrix.det_fin_two_of]
      linear_combination hdetP)⟩
  refine ⟨X, Δ, ((a + d) - 2) / Δ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, lowUp, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, ← hd] <;>
    field_simp <;> simp only [hw0, hw1, hΔdef] <;> first | ring1 | linear_combination (-v0) * hdet' | linear_combination (-v1) * hdet'

end CFSG.LeanEval.Ore.OmegaMinus
