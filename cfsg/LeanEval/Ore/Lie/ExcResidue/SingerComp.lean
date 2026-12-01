module

public import LeanEval.Ore.Lie.ExcResidue.TwoData
public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFStatement

/-! The transvection word `SE7`/`SE8` is the companion matrix of the primitive polynomial. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.TwoData

open Polynomial

/-- `x^7 + x + 1`. -/
@[expose] noncomputable def fE7 : (ZMod 2)[X] := X ^ 7 + X + 1
/-- `x^8 + x^4 + x^3 + x^2 + 1`. -/
@[expose] noncomputable def fE8 : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

theorem fE7_natDegree : fE7.natDegree = 7 := by unfold fE7; compute_degree!
theorem fE8_natDegree : fE8.natDegree = 8 := by unfold fE8; compute_degree!

theorem fE7_coeff (i : ℕ) : fE7.coeff i = if i = 0 ∨ i = 1 ∨ i = 7 then 1 else 0 := by
  simp only [fE7, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h7 : i = 7 <;> subst_vars <;> simp_all <;> omega

theorem fE8_coeff (i : ℕ) :
    fE8.coeff i = if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 8 then 1 else 0 := by
  simp only [fE8, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;> by_cases h4 : i = 4 <;>
    by_cases h8 : i = 8 <;> subst_vars <;> simp_all <;> omega

theorem twProd_E7_mat :
    ((twProd (ZMod 2) 6 SE7 : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2)) : Matrix (Fin 7) (Fin 7) (ZMod 2)) =
      Matrix.of fun (i j : Fin 7) =>
        (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) +
          (if (j : ℕ) + 1 = 7 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) else 0) := by
  decide +kernel

theorem twProd_E7_entries (i j : Fin 7) :
    ((twProd (ZMod 2) 6 SE7 : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2)) : Matrix (Fin 7) (Fin 7) (ZMod 2)) i j =
      (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) +
        (if (j : ℕ) + 1 = 7 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) else 0) := by
  rw [twProd_E7_mat]; rfl

theorem twProd_E8_mat :
    ((twProd (ZMod 2) 7 SE8 : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2)) : Matrix (Fin 8) (Fin 8) (ZMod 2)) =
      Matrix.of fun (i j : Fin 8) =>
        (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) +
          (if (j : ℕ) + 1 = 8 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 then 1 else 0) else 0) := by
  decide +kernel

theorem twProd_E8_entries (i j : Fin 8) :
    ((twProd (ZMod 2) 7 SE8 : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2)) : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j =
      (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) +
        (if (j : ℕ) + 1 = 8 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 then 1 else 0) else 0) := by
  rw [twProd_E8_mat]; rfl

/-- `twProd (ZMod 2) 6 SE7` is `compMat fE7` (reindexed along `natDegree fE7 = 7`). -/
theorem twProd_E7_eq_compMat : ∀ i j : Fin 7,
    ((twProd (ZMod 2) 6 SE7 : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2)) : Matrix (Fin 7) (Fin 7) (ZMod 2)) i j =
      compMat fE7 (Fin.cast fE7_natDegree.symm i) (Fin.cast fE7_natDegree.symm j) := by
  intro i j
  rw [twProd_E7_entries]
  simp only [compMat, Matrix.of_apply, Fin.val_cast, fE7_natDegree, fE7_coeff]
  fin_cases i <;> fin_cases j <;> simp

/-- `twProd (ZMod 2) 7 SE8` is `compMat fE8` (reindexed along `natDegree fE8 = 8`). -/
theorem twProd_E8_eq_compMat : ∀ i j : Fin 8,
    ((twProd (ZMod 2) 7 SE8 : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2)) : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j =
      compMat fE8 (Fin.cast fE8_natDegree.symm i) (Fin.cast fE8_natDegree.symm j) := by
  intro i j
  rw [twProd_E8_entries]
  simp only [compMat, Matrix.of_apply, Fin.val_cast, fE8_natDegree, fE8_coeff]
  fin_cases i <;> fin_cases j <;> simp

end CFSG.LeanEval.Ore.ExcResidue.TwoData
