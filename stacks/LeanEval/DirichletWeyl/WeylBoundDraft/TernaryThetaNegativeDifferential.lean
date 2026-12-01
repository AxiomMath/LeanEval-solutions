module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaMajorantDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaNegativeDifferential
open TernaryTraceZero TernaryThetaMajorantDifferential

def N (x y : ℝ) (w : Fin 3 → ℝ) : ℝ := V x w / y - y * w 2

def Nx (x y : ℝ) (w : Fin 3 → ℝ) : ℝ := 2 * U x w / y

def Nxx (_x y : ℝ) (w : Fin 3 → ℝ) : ℝ := -2 * w 2 / y

def Ny (x y : ℝ) (w : Fin 3 → ℝ) : ℝ := -V x w / y^2 - w 2

def Nyy (x y : ℝ) (w : Fin 3 → ℝ) : ℝ := 2 * V x w / y^3

lemma N_eq_negative (z : UpperHalfPlane) (w : Fin 3 → ℝ) :
    N z.re z.im w = TernaryThetaOddSchwartz.negative z w := by
  rw [TernaryThetaOddSchwartz.negative_formula]
  rfl

lemma derivative_x (x y : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => N t y w) (Nx x y w) x := by
  exact ((deriv_V x w).div_const y).sub_const (y*w 2)

lemma derivative_xx (x y : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => Nx t y w) (Nxx x y w) x := by
  refine (((deriv_U x w).const_mul 2).div_const y :
    HasDerivAt (fun t => Nx t y w) _ x).congr_deriv ?_
  simp [Nxx]

lemma derivative_y (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => N x t w) (Ny x y w) y := by
  refine (((hasDerivAt_const y (V x w)).div (hasDerivAt_id y) hy).sub
    ((hasDerivAt_id y).mul_const (w 2)) :
      HasDerivAt (fun t => N x t w) _ y).congr_deriv ?_
  simp [Ny]

lemma derivative_yy (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => Ny x t w) (Nyy x y w) y := by
  refine ((((hasDerivAt_const y (-V x w)).div ((hasDerivAt_id y).pow 2)
    (pow_ne_zero 2 hy)).sub_const (w 2)) :
      HasDerivAt (fun t => Ny x t w) _ y).congr_deriv ?_
  simp only [Nyy,Pi.pow_apply,id_eq]
  field_simp
  ring

lemma majorant_eq (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    R x y w = quadratic w + N x y w ^ 2 / 2 := by
  unfold R N U V quadratic
  field_simp
  ring

lemma laplacian_N (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    y^2 * (Nxx x y w + Nyy x y w) = 2 * N x y w := by
  unfold Nxx Nyy N
  field_simp
  ring

lemma gradient_N (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    y^2 * (Nx x y w ^ 2 + Ny x y w ^ 2) = N x y w ^ 2 + 4 * quadratic w := by
  unfold Nx Ny N U V quadratic
  field_simp
  ring

lemma gradient_NR (x y : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    y^2 * (Nx x y w * Rx x y w + Ny x y w * Ry x y w) =
      2 * N x y w * (R x y w + quadratic w) := by
  unfold Nx Ny N Rx Ry R U V quadratic
  field_simp
  ring

end DirichletWeylBound.TernaryThetaNegativeDifferential
