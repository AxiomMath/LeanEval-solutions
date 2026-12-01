module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normal forms for non-scalar matrices of `SL₃(F)`

Every non-scalar `A ∈ SL₃(F)` satisfies `A P = P T` for some `P ∈ SL₃(F)` and `T` of one of two shapes:
`[[0,0,z⁻¹],[1,0,s],[0,z,t]]` (cyclic vector, `z ≠ 0`) or `[[0,x,u],[1,y,s],[0,0,t]]` with `x t = -1`
(an invariant plane).
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- matrix with the given columns -/
@[expose] def colsM (c0 c1 c2 : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => ![c0, c1, c2] j i

theorem colsM_mulVec_e (c0 c1 c2 : Fin 3 → F) (b : Fin 3 → F) :
    (colsM c0 c1 c2).mulVec b = b 0 • c0 + b 1 • c1 + b 2 • c2 := by
  ext i
  simp [colsM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem mul_colsM (A : Matrix (Fin 3) (Fin 3) F) (c0 c1 c2 : Fin 3 → F) :
    A * colsM c0 c1 c2 = colsM (A.mulVec c0) (A.mulVec c1) (A.mulVec c2) := by
  ext i j
  fin_cases j <;> simp [colsM, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem det_colsM (c0 c1 c2 : Fin 3 → F) :
    (colsM c0 c1 c2).det =
      c0 0 * (c1 1 * c2 2 - c2 1 * c1 2) - c1 0 * (c0 1 * c2 2 - c2 1 * c0 2) +
        c2 0 * (c0 1 * c1 2 - c1 1 * c0 2) := by
  simp [colsM, Matrix.det_fin_three]
  ring

theorem colsM_mul (c0 c1 c2 : Fin 3 → F) (x y u s t z : F) :
    colsM c0 c1 c2 * !![0, x, u; 1, y, s; 0, z, t] =
      colsM c1 (x • c0 + y • c1 + z • c2) (u • c0 + s • c1 + t • c2) := by
  ext i j
  fin_cases j <;> simp [colsM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring


/-- a non-scalar matrix has a vector `v` and a unit vector `e_i` with `det [v | A v | e_i] ≠ 0` -/
theorem exists_cyclic_pair (A : Matrix (Fin 3) (Fin 3) F) (hA : ∀ a : F, A ≠ a • 1) :
    ∃ (v : Fin 3 → F) (i : Fin 3),
      (colsM v (A.mulVec v) (Pi.single i 1)).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h : ∀ v i, (colsM v (A.mulVec v) (Pi.single i 1)).det = 0 := hcon
  have e : ∀ (v : Fin 3 → F) (i : Fin 3), (colsM v (A.mulVec v) (Pi.single i 1)).det = 0 :=h
  apply hA (A 0 0)
  have h0 := fun i => e ![1, 0, 0] i
  have h1 := fun i => e ![0, 1, 0] i
  have h2 := fun i => e ![0, 0, 1] i
  have h3 := fun i => e ![1, 1, 0] i
  have h4 := fun i => e ![0, 1, 1] i
  simp only [det_colsM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4
  have g00 := h0 0; have g01 := h0 1; have g02 := h0 2
  have g10 := h1 0; have g11 := h1 1; have g12 := h1 2
  have g20 := h2 0; have g21 := h2 1; have g22 := h2 2
  have g30 := h3 0; have g31 := h3 1; have g32 := h3 2
  have g40 := h4 0; have g41 := h4 1; have g42 := h4 2
  simp at g00 g01 g02 g10 g11 g12 g20 g21 g22 g30 g31 g32 g40 g41 g42
  have d1 : A 1 1 = A 0 0 := by linear_combination g32 - g02 + g12
  have d2 : A 2 2 = A 0 0 := by linear_combination g40 - g10 + g20 + d1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> first | assumption | exact d1 | exact d2


theorem colsM_coords (c0 c1 c2 : Fin 3 → F) (hdet : (colsM c0 c1 c2).det = 1) (b : Fin 3 → F) :
    ∃ x y z : F, b = x • c0 + y • c1 + z • c2 := by
  refine ⟨((colsM c0 c1 c2)⁻¹.mulVec b) 0, ((colsM c0 c1 c2)⁻¹.mulVec b) 1,
    ((colsM c0 c1 c2)⁻¹.mulVec b) 2, ?_⟩
  rw [← colsM_mulVec_e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by simp [hdet]),
    Matrix.one_mulVec]

theorem colsM_coords_unique (c0 c1 c2 : Fin 3 → F) (hdet : (colsM c0 c1 c2).det = 1)
    (x y z x' y' z' : F) (h : x • c0 + y • c1 + z • c2 = x' • c0 + y' • c1 + z' • c2) :
    x = x' ∧ y = y' ∧ z = z' := by
  have e1 : (colsM c0 c1 c2).mulVec ![x, y, z] = x • c0 + y • c1 + z • c2 := by
    rw [colsM_mulVec_e]; simp
  have e2 : (colsM c0 c1 c2).mulVec ![x', y', z'] = x' • c0 + y' • c1 + z' • c2 := by
    rw [colsM_mulVec_e]; simp
  have h3 : (colsM c0 c1 c2).mulVec ![x, y, z] = (colsM c0 c1 c2).mulVec ![x', y', z'] := by
    rw [e1, e2, h]
  have h4 := congrArg (fun b => (colsM c0 c1 c2)⁻¹.mulVec b) h3
  simp only [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (show IsUnit (colsM c0 c1 c2).det by simp [hdet]),
    Matrix.one_mulVec] at h4
  have a0 := congrFun h4 0
  have a1 := congrFun h4 1
  have a2 := congrFun h4 2
  simp at a0 a1 a2
  exact ⟨a0, a1, a2⟩

theorem shape_gen (A : Matrix (Fin 3) (Fin 3) F) (c0 c2 : Fin 3 → F)
    (hdet : (colsM c0 (A.mulVec c0) c2).det = 1) :
    ∃ x y z u s t : F, A.mulVec (A.mulVec c0) = x • c0 + y • A.mulVec c0 + z • c2 ∧
      A.mulVec c2 = u • c0 + s • A.mulVec c0 + t • c2 ∧
      A * colsM c0 (A.mulVec c0) c2 =
      colsM c0 (A.mulVec c0) c2 * !![0, x, u; 1, y, s; 0, z, t] := by
  obtain ⟨x, y, z, hx⟩ := colsM_coords _ _ _ hdet (A.mulVec (A.mulVec c0))
  obtain ⟨u, s, t, hu⟩ := colsM_coords _ _ _ hdet (A.mulVec c2)
  refine ⟨x, y, z, u, s, t, hx, hu, ?_⟩
  rw [mul_colsM, colsM_mul, ← hx, ← hu]

theorem det_colsM_smul (c0 c1 c2 : Fin 3 → F) (r : F) :
    (colsM c0 c1 (r • c2)).det = r * (colsM c0 c1 c2).det := by
  simp only [det_colsM, Pi.smul_apply, smul_eq_mul]; ring

theorem det_colsM_comb (c0 c1 c2 : Fin 3 → F) (x y z : F) :
    (colsM c0 c1 (x • c0 + y • c1 + z • c2)).det = z * (colsM c0 c1 c2).det := by
  simp only [det_colsM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end CFSG.LeanEval.Ore.TwistedE6Core
