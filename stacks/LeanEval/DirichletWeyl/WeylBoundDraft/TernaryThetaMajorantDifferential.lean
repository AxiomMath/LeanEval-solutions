module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import all Mathlib.Basic.Real.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaMajorantDifferential
open TernaryTraceZero TernaryThetaMajorant TernaryThetaCoordinates

def U (x : ℝ) (w : Fin 3 → ℝ) : ℝ := w 0 - x * w 2
def V (x : ℝ) (w : Fin 3 → ℝ) : ℝ := w 1 + 2 * x * w 0 - x ^ 2 * w 2

def R (x y : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  U x w ^ 2 + V x w ^ 2 / (2 * y ^ 2) + y ^ 2 * w 2 ^ 2 / 2

def Rx (x y : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  -2 * w 2 * U x w + 2 * U x w * V x w / y ^ 2

def Rxx (x y : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  2 * w 2 ^ 2 + (4 * U x w ^ 2 - 2 * w 2 * V x w) / y ^ 2

def Ry (x y : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  -(V x w ^ 2) / y ^ 3 + y * w 2 ^ 2

def Ryy (x y : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  3 * V x w ^ 2 / y ^ 4 + w 2 ^ 2

lemma R_eq_majorant (z : UpperHalfPlane) (w : Fin 3 → ℝ) :
    R z.re z.im w = majorant z w := (majorant_coordinates z w).symm

lemma deriv_U (x : ℝ) (w : Fin 3 → ℝ) : HasDerivAt (fun t => U t w) (-w 2) x := by
  simpa [U] using (hasDerivAt_const x (w 0)).fun_sub ((hasDerivAt_id x).mul_const (w 2))

lemma deriv_V (x : ℝ) (w : Fin 3 → ℝ) : HasDerivAt (fun t => V t w) (2 * U x w) x := by
  refine (((hasDerivAt_const x (w 1)).fun_add (((hasDerivAt_id x).const_mul 2).mul_const (w 0))).fun_sub
    (((hasDerivAt_id x).pow 2).mul_const (w 2))).congr_deriv ?_
  simp [U]
  ring

lemma deriv_Rx (x y : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => R t y w) (Rx x y w) x := by
  refine ((((deriv_U x w).pow 2).fun_add (((deriv_V x w).pow 2).div_const (2 * y ^ 2))).fun_add
    (hasDerivAt_const x (y ^ 2 * w 2 ^ 2 / 2))).congr_deriv ?_
  simp [Rx]
  ring

lemma deriv_Rxx (x y : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => Rx t y w) (Rxx x y w) x := by
  refine (((deriv_U x w).const_mul (-2 * w 2 )).fun_add
    ((((deriv_U x w).const_mul 2).mul (deriv_V x w)).div_const (y ^ 2))).congr_deriv ?_
  simp [Rxx]
  ring

lemma deriv_Ry (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => R x t w) (Ry x y w) y := by
  refine (((hasDerivAt_const y (U x w ^ 2 )).fun_add
    ((hasDerivAt_const y (V x w ^ 2)).div (((hasDerivAt_id y).pow 2).const_mul 2)
      (by simpa using mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (pow_ne_zero 2 hy)))).fun_add ((((hasDerivAt_id y).pow 2).mul_const (w 2 ^ 2)).div_const 2)).congr_deriv ?_
  simp only [Ry, Pi.pow_apply, id_eq]
  field_simp
  ring

lemma deriv_Ryy (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => Ry x t w) (Ryy x y w) y := by
  refine (((hasDerivAt_const y (-(V x w ^ 2))).div ((hasDerivAt_id y).pow 3)
    (pow_ne_zero _ hy)).fun_add ((hasDerivAt_id y).mul_const (w 2 ^ 2))).congr_deriv ?_
  simp only [Ryy, Pi.pow_apply, id_eq]
  field_simp
  ring

lemma laplacian_R (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    y ^ 2 * (Rxx x y w + Ryy x y w) = 6 * R x y w - 2 * quadratic w := by
  unfold Rxx Ryy R U V quadratic
  field_simp
  ring

lemma gradient_R (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    y ^ 2 * (Rx x y w ^ 2 + Ry x y w ^ 2) = 4 * (R x y w ^ 2 - quadratic w ^ 2) := by
  unfold Rx Ry R U V quadratic
  field_simp
  ring

end DirichletWeylBound.TernaryThetaMajorantDifferential
