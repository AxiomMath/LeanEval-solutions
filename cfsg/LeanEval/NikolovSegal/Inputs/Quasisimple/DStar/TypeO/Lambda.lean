module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# `Λ²` of a `4 × 4` matrix in the hyperbolic frame (node `qs-dstar-typeO-lambda`)

Frame of `Λ² K⁴` (Pfaffian form `y₁₂y₃₄ − y₁₃y₂₄ + y₁₄y₂₃`): `u = (f₁₂, f₃₄, f₁₃, -f₂₄, f₁₄, f₂₃)`;
pairs `(u₀,u₁), (u₂,u₃), (u₄,u₅)` are hyperbolic.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open Matrix

variable {R : Type*} [CommRing R]

/-- the pair of `Fin 4` indices of `f_{ab}` for frame vector `c` -/
@[expose] def lamPr : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]

/-- the sign of frame vector `c` -/
@[expose] def lamEps : Fin 6 → ℤ := ![1, 1, 1, -1, 1, 1]

/-- matrix of `Λ² M` in the frame -/
@[expose] def lam (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c => (lamEps r * lamEps c : ℤ) •
    (M (lamPr r).1 (lamPr c).1 * M (lamPr r).2 (lamPr c).2 -
      M (lamPr r).2 (lamPr c).1 * M (lamPr r).1 (lamPr c).2)

theorem lam_mul (M N : Matrix (Fin 4) (Fin 4) R) : lam (M * N) = lam M * lam N := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [lam, lamPr, lamEps, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring


/-- frame index of `(k, r)` (`true` = first of the pair) -/
@[expose] def fr (k : Fin 3) (r : Bool) : Fin 6 := ⟨2 * k.val + (if r then 0 else 1), by
  have := k.2; split_ifs <;> omega⟩

/-- the matrix of the long root element `(i,s;j,t;c)` on the frame (acting on columns) -/
@[expose] def rootMat (i : Fin 3) (s : Bool) (j : Fin 3) (t : Bool) (c : R) :
    Matrix (Fin 6) (Fin 6) R :=
  1 + Matrix.of (fun r k => if r = fr i s ∧ k = fr j (!t) then c else 0) -
    Matrix.of (fun r k => if r = fr j t ∧ k = fr i (!s) then c else 0)

theorem lam_one : lam (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [lam, lamPr, lamEps, Matrix.one_apply]

theorem lam_smul_one (c : R) : lam (c • (1 : Matrix (Fin 4) (Fin 4) R)) = (c ^ 2) • 1 := by
  ext r k
  fin_cases r <;> fin_cases k <;> simp [lam, lamPr, lamEps, Matrix.one_apply] <;> ring

theorem lam_transvection_01 (c : R) :
    lam (transvection (0 : Fin 4) 1 c) = rootMat 1 true 2 true c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_02 (c : R) :
    lam (transvection (0 : Fin 4) 2 c) = rootMat 0 true 2 true (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_03 (c : R) :
    lam (transvection (0 : Fin 4) 3 c) = rootMat 0 true 1 true c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_10 (c : R) :
    lam (transvection (1 : Fin 4) 0 c) = rootMat 1 false 2 false (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_12 (c : R) :
    lam (transvection (1 : Fin 4) 2 c) = rootMat 0 true 1 false c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_13 (c : R) :
    lam (transvection (1 : Fin 4) 3 c) = rootMat 0 true 2 false c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_20 (c : R) :
    lam (transvection (2 : Fin 4) 0 c) = rootMat 0 false 2 false c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_21 (c : R) :
    lam (transvection (2 : Fin 4) 1 c) = rootMat 0 false 1 true (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_23 (c : R) :
    lam (transvection (2 : Fin 4) 3 c) = rootMat 1 true 2 false c := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_30 (c : R) :
    lam (transvection (3 : Fin 4) 0 c) = rootMat 0 false 1 false (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_31 (c : R) :
    lam (transvection (3 : Fin 4) 1 c) = rootMat 0 false 2 true (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

theorem lam_transvection_32 (c : R) :
    lam (transvection (3 : Fin 4) 2 c) = rootMat 1 false 2 true (-c) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [lam, lamPr, lamEps, rootMat, fr, transvection, Matrix.single, Matrix.one_apply] <;> ring

end NikolovSegal.Quasisimple.DStar.TypeO
