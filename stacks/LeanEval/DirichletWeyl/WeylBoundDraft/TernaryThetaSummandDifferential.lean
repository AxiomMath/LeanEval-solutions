module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaMajorantDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNormalizedExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPartialDerivatives
import all Mathlib.Basic.Real.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaSummandDifferential
open Complex Filter TernaryTraceZero TernaryThetaMajorantDifferential

/-- Ordinary coordinates for the genuinely normalized Gaussian, with a free real scale. -/
def kernel (a x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  (Real.sqrt v : ℂ) * exp (-(a : ℂ) * (v : ℂ) * (R x y w : ℂ) +
    (a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ))

def dx (a x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  -(a : ℂ) * (v : ℂ) * (Rx x y w : ℂ) * kernel a x y u v w

def dy (a x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  -(a : ℂ) * (v : ℂ) * (Ry x y w : ℂ) * kernel a x y u v w

lemma derivative_x (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => kernel a t y u v w) (dx a x y u v w) x :=
  TernaryThetaNormalizedExponential.exp_chain (deriv_Rx x y w)
    (-(a : ℂ) * (v : ℂ)) ((a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ)) (Real.sqrt v : ℂ)

lemma derivative_dx (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t => dx a t y u v w)
      (((a : ℂ) ^ 2 * (v : ℂ) ^ 2 * (Rx x y w : ℂ) ^ 2 -
        (a : ℂ) * (v : ℂ) * (Rxx x y w : ℂ)) * kernel a x y u v w) x := by
  convert TernaryThetaNormalizedExponential.exp_chain_first (deriv_Rx x y w)
    (deriv_Rxx x y w) (-(a : ℂ) * (v : ℂ))
    ((a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ)) (Real.sqrt v : ℂ) using 1
  · rfl
  · unfold kernel
    ring

lemma derivative_y (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => kernel a x t u v w) (dy a x y u v w) y :=
  TernaryThetaNormalizedExponential.exp_chain (deriv_Ry x y w hy)
    (-(a : ℂ) * (v : ℂ)) ((a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ)) (Real.sqrt v : ℂ)

lemma derivative_dy (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => dy a x t u v w)
      (((a : ℂ) ^ 2 * (v : ℂ) ^ 2 * (Ry x y w : ℂ) ^ 2 -
        (a : ℂ) * (v : ℂ) * (Ryy x y w : ℂ)) * kernel a x y u v w) y := by
  convert TernaryThetaNormalizedExponential.exp_chain_first (deriv_Ry x y w hy)
    (deriv_Ryy x y w hy) (-(a : ℂ) * (v : ℂ))
    ((a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ)) (Real.sqrt v : ℂ) using 1
  · rfl
  · unfold kernel
    ring

lemma second_x (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (deriv (fun t => kernel a t y u v w)) x =
      ((a : ℂ) ^ 2 * (v : ℂ) ^ 2 * (Rx x y w : ℂ) ^ 2 -
        (a : ℂ) * (v : ℂ) * (Rxx x y w : ℂ)) * kernel a x y u v w := by
  have he : deriv (fun t => kernel a t y u v w) = fun t => dx a t y u v w :=
    funext (fun t => (derivative_x a t y u v w).deriv)
  rw [he]
  exact (derivative_dx a x y u v w).deriv

lemma second_y (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => kernel a x t u v w)) y =
      ((a : ℂ) ^ 2 * (v : ℂ) ^ 2 * (Ry x y w : ℂ) ^ 2 -
        (a : ℂ) * (v : ℂ) * (Ryy x y w : ℂ)) * kernel a x y u v w := by
  have he : deriv (fun t => kernel a x t u v w) =ᶠ[nhds y] fun t => dy a x t u v w := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (derivative_y a x t u v w ht.ne').deriv
  exact he.deriv_eq.trans (derivative_dy a x y u v w hy.ne').deriv

lemma kernel_affine_u (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    kernel a x y u v w = (Real.sqrt v : ℂ) *
      exp (((a : ℂ) * I * ((quadratic w : ℝ) : ℂ)) * (u : ℂ) -
        (a : ℂ) * (v : ℂ) * (R x y w : ℂ)) := by
  unfold kernel
  congr 2
  ring

lemma derivative_u (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (fun t => kernel a x y t v w) u =
      ((a : ℂ) * I * ((quadratic w : ℝ) : ℂ)) * kernel a x y u v w := by
  simp_rw [kernel_affine_u, sub_eq_add_neg]
  have h := TernaryThetaPartialDerivatives.iterated_affine_exp 1
    ((a : ℂ) * I * ((quadratic w : ℝ) : ℂ)) (-(a : ℂ) * (v : ℂ) * (R x y w : ℂ))
    (Real.sqrt v : ℂ) u
  simp only [iteratedDeriv_one, pow_one] at h
  convert h using 1 <;> ring_nf

lemma second_u (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (deriv (fun t => kernel a x y t v w)) u =
      -((a : ℂ) ^ 2 * ((quadratic w : ℝ) : ℂ) ^ 2) * kernel a x y u v w := by
  simp_rw [kernel_affine_u, sub_eq_add_neg]
  have h := TernaryThetaPartialDerivatives.iterated_affine_exp 2
    ((a : ℂ) * I * ((quadratic w : ℝ) : ℂ)) (-(a : ℂ) * (v : ℂ) * (R x y w : ℂ))
    (Real.sqrt v : ℂ) u
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  convert h using 1
  · congr 2
    funext t
    congr 2
    ring
  · rw [mul_pow, mul_pow, I_sq]
    ring_nf

lemma kernel_normalized_exp (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    kernel a x y u v w = TernaryThetaNormalizedExponential.value
      (-(a : ℂ) * (R x y w : ℂ)) ((a : ℂ) * I * (u : ℂ) * ((quadratic w : ℝ) : ℂ)) v := by
  unfold kernel TernaryThetaNormalizedExponential.value
  congr 2
  ring

lemma derivative_v (a x y u v : ℝ) (w : Fin 3 → ℝ) (hv : 0 < v) :
    deriv (fun t => kernel a x y u t w) v =
      (-(a : ℂ) * (R x y w : ℂ) + 1 / (2 * (v : ℂ))) * kernel a x y u v w := by
  simp_rw [kernel_normalized_exp]
  exact (TernaryThetaNormalizedExponential.derivative hv _ _).deriv

lemma second_v (a x y u v : ℝ) (w : Fin 3 → ℝ) (hv : 0 < v) :
    deriv (deriv (fun t => kernel a x y u t w)) v =
      ((a : ℂ) ^ 2 * (R x y w : ℂ) ^ 2 - (a : ℂ) * (R x y w : ℂ) / (v : ℂ) -
        1 / (4 * (v : ℂ) ^ 2)) * kernel a x y u v w := by
  simp_rw [kernel_normalized_exp]
  rw [TernaryThetaNormalizedExponential.second_derivative hv]
  unfold TernaryThetaNormalizedExponential.second
  ring

/-- Literal weight-k hyperbolic differential operator in real coordinates. -/
def weightLap (k : ℝ) (F : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  -(v : ℂ) ^ 2 * (deriv (deriv (fun t => F t v)) u + deriv (deriv (fun t => F u t)) v) +
    I * (k : ℂ) * (v : ℂ) * deriv (fun t => F t v) u -
    (k : ℂ) * (v : ℂ) * deriv (fun t => F u t) v

/-- The normalized scalar identity has no additive eigenvalue shift. -/
lemma intertwining (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : 0 < y) (hv : 0 < v) :
    weightLap 0 (fun s t => kernel a s t u v w) x y =
      4 * weightLap (1 / 2) (fun s t => kernel a x y s t w) u v := by
  have hL : (y : ℂ) ^ 2 * ((Rxx x y w : ℂ) + (Ryy x y w : ℂ)) =
      6 * (R x y w : ℂ) - 2 * ((quadratic w : ℝ) : ℂ) := by
    exact_mod_cast laplacian_R x y w hy.ne'
  have hG : (y : ℂ) ^ 2 * ((Rx x y w : ℂ) ^ 2 + (Ry x y w : ℂ) ^ 2) =
      4 * ((R x y w : ℂ) ^ 2 - ((quadratic w : ℝ) : ℂ) ^ 2) := by
    exact_mod_cast gradient_R x y w hy.ne'
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [weightLap, ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero,
    second_x, second_y a x y u v w hy, second_u, second_v a x y u v w hv,
    derivative_u, derivative_v a x y u v w hv, ofReal_div, ofReal_one, ofReal_ofNat]
  rw [show I * (1 / 2 : ℂ) * (v : ℂ) * ((a : ℂ) * I * ((quadratic w : ℝ) : ℂ) * kernel a x y u v w) =
      -((a : ℂ) * (v : ℂ) * ((quadratic w : ℝ) : ℂ) * kernel a x y u v w) / 2 by
        calc
          _ = (I * I) * ((a : ℂ) * (v : ℂ) * ((quadratic w : ℝ) : ℂ) * kernel a x y u v w) / 2 := by ring
          _ = _ := by rw [I_mul_I]; ring]
  field_simp
  linear_combination -4 * (a : ℂ)^2 * (v : ℂ)^2 * kernel a x y u v w * hG +
    4 * (a : ℂ) * (v : ℂ) * kernel a x y u v w * hL

lemma kernel_eq_scalarTerm (z τ : UpperHalfPlane) (w : Fin 3 → ℝ) :
    kernel (2 * Real.pi) z.re z.im τ.re τ.im w =
      (Real.sqrt τ.im : ℂ) * TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im w := by
  unfold kernel TernaryThetaPartialDerivatives.scalarTerm
    TernaryThetaPartialDerivatives.uFactor TernaryThetaPartialDerivatives.vFactor
  rw [R_eq_majorant]
  congr 2
  push_cast
  ring

end DirichletWeylBound.TernaryThetaSummandDifferential
