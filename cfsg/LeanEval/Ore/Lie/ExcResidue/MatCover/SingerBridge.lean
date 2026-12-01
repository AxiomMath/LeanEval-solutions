module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.SingerCover

/-!
# `S7`, `S8` are the companion matrices of `X^7+X+1`, `X^8+X^4+X^3+X^2+1`
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

lemma toPoly_131 : toPoly 131 = (X ^ 7 + X + 1 : (ZMod 2)[X]) := by
  ext j
  rw [coeff_toPoly]
  by_cases hj : j < 8
  · interval_cases j <;> simp [coeff_X_pow, coeff_X, coeff_one] <;> decide
  · have : (131 : ℕ).testBit j = false := Nat.testBit_eq_false_of_lt (by
      calc 131 < 2 ^ 8 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [this, coeff_X_pow, coeff_X, coeff_one]
    have h1 : j ≠ 7 := by omega
    have h2 : 1 ≠ j := by omega
    have h3 : j ≠ 0 := by omega
    simp [h1, h2, h3]

lemma toPoly_285 : toPoly 285 = (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  ext j
  rw [coeff_toPoly]
  by_cases hj : j < 9
  · interval_cases j <;> simp [coeff_X_pow, coeff_X, coeff_one] <;> decide
  · have : (285 : ℕ).testBit j = false := Nat.testBit_eq_false_of_lt (by
      calc 285 < 2 ^ 9 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [this, coeff_X_pow, coeff_X, coeff_one]
    have h1 : j ≠ 8 := by omega
    have h2 : j ≠ 4 := by omega
    have h3 : j ≠ 3 := by omega
    have h4 : j ≠ 2 := by omega
    have h5 : j ≠ 0 := by omega
    have h6 : 1 ≠ j := by omega
    simp [h1, h2, h3, h4, h5, h6]

lemma S7_entry (i j : Fin 7) :
    (S7 : Matrix (Fin 7) (Fin 7) (ZMod 2)) i j =
      cmE 7 (fun k => if (131 : ℕ).testBit k then 1 else 0) i j := by
  have : ∀ i j : Fin 7, bitMat 7 Cover7.S i j = cmE 7 (fun k => if (131 : ℕ).testBit k then 1 else 0) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact this i j

lemma S8_entry (i j : Fin 8) :
    (S8 : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j =
      cmE 8 (fun k => if (285 : ℕ).testBit k then 1 else 0) i j := by
  have : ∀ i j : Fin 8, bitMat 8 Cover8.S i j = cmE 8 (fun k => if (285 : ℕ).testBit k then 1 else 0) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact this i j

/-- `S7` is `compMat (X^7+X+1)`, with `h : (X^7+X+1).natDegree = 7`. -/
lemma S7_eq_compMat (h : (X ^ 7 + X + 1 : (ZMod 2)[X]).natDegree = 7) (i j : Fin 7) :
    (S7 : Matrix (Fin 7) (Fin 7) (ZMod 2)) i j =
      compMat (X ^ 7 + X + 1 : (ZMod 2)[X]) (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  have h131 : (toPoly 131).natDegree = 7 := by rw [toPoly_131]; exact h
  rw [S7_entry, compMat_eq_cmE]
  simp only [Fin.val_cast, h, ← toPoly_131, h131]
  congr 1
  funext k; rw [coeff_toPoly]

lemma S8_eq_compMat (h : (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 8)
    (i j : Fin 8) :
    (S8 : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j =
      compMat (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  have h285 : (toPoly 285).natDegree = 8 := by rw [toPoly_285]; exact h
  rw [S8_entry, compMat_eq_cmE]
  simp only [Fin.val_cast, h, ← toPoly_285, h285]
  congr 1
  funext k; rw [coeff_toPoly]

end CFSG.LeanEval.Ore.ExcResidue
