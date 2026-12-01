module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianMultiplier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPartialGaussianPoisson
open Classical Complex FourierTransform
open scoped SchwartzMap

/-- Genuine scalar Gaussian for horizontal row Poisson summation. -/
def gaussian (b : ℝ) (hb : 0<b) : 𝓢(ℝ,ℂ) :=
  SchwartzGaussianMultiplier.gaussian (Real.pi*b) (mul_pos Real.pi_pos hb)

lemma gaussian_apply (b : ℝ) (hb : 0<b) (u : ℝ) :
    gaussian b hb u=Complex.exp (-(Real.pi:ℂ)*b*(u:ℂ)^2) := by
  rw [gaussian,SchwartzGaussianMultiplier.gaussian_apply,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma fourier_gaussian (b : ℝ) (hb : 0<b) (ξ : ℝ) :
    fourier (gaussian b hb) ξ=(b:ℂ)^(-(1/2:ℂ))*Complex.exp (-(Real.pi:ℂ)/b*(ξ:ℂ)^2) := by
  rw [SchwartzMap.fourier_coe]
  have he : (gaussian b hb : ℝ→ℂ)=(fun u : ℝ=>Complex.exp (-(Real.pi:ℂ)*b*(u:ℂ)^2)) :=
    funext (gaussian_apply b hb)
  rw [he,fourier_gaussian_pi (by simpa using hb)]
  rw [Complex.cpow_neg,one_div]

variable (q : ℕ) [NeZero q]

/-- Literal original integer row of the binary theta kernel, with c and d in their original order. -/
def row (K : ZMod q→ZMod q→ℂ) (c : ℤ) (x y t : ℝ) : ℂ :=
  ∑'d : ℤ,K (c:ZMod q) (d:ZMod q)*
    Complex.exp (-((Real.pi*t:ℝ):ℂ)*(((d:ℝ)+c*x)^2/y+y*c^2:ℝ))

omit [NeZero q] in
lemma row_eq (K : ZMod q→ZMod q→ℂ) (c : ℤ) (x : ℝ) {y t : ℝ} (hy : 0<y) (ht : 0<t) :
    row q K c x y t=Complex.exp (-((Real.pi*t*y*(c:ℝ)^2:ℝ):ℂ))*
      ∑'d : ℤ,K (c:ZMod q) (d:ZMod q)*gaussian (t/y) (div_pos ht hy) ((c:ℝ)*x+d) := by
  rw [row,←tsum_mul_left]
  apply tsum_congr
  intro d
  rw [gaussian_apply,mul_left_comm,←Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- Actual partial Poisson expansion of each complete horizontal theta row. Its inverse Fourier
phase is positive, so the original negative finite DFT remains evaluated at -m. -/
lemma row_poisson (K : ZMod q→ZMod q→ℂ) (c : ℤ) (x : ℝ) {y t : ℝ} (hy : 0<y) (ht : 0< t) :
    row q K c x y t=
      Complex.exp (-((Real.pi*t*y*(c:ℝ)^2:ℝ):ℂ))*(t/y:ℂ)^(-(1/2:ℂ))*
      ∑'m : ℤ,BoundaryPartialFourier.value q K (c:ZMod q) (-(m:ZMod q))*
        Complex.exp (-(Real.pi:ℂ)/(t/y:ℂ)*((m:ℝ)/(q:ℝ):ℂ)^2)*
          Complex.exp (2*Real.pi*I*m*((c:ℝ)*x/(q:ℝ))) := by
  rw [row_eq q K c x hy ht,BoundaryPartialPoisson.row_poisson]
  simp only [fourier_gaussian]
  have he (m : ℤ) : BoundaryPartialFourier.value q K (c:ZMod q) (-(m:ZMod q))*
      (((t/y:ℝ):ℂ)^(-(1/2:ℂ))*Complex.exp (-(Real.pi:ℂ)/((t/y:ℝ):ℂ)*((m:ℝ)/(q:ℝ):ℂ)^2))*
        Complex.exp (2*Real.pi*I*m*((c:ℝ)*x/(q:ℝ)))=
      ((t/y:ℝ):ℂ)^(-(1/2:ℂ))*(BoundaryPartialFourier.value q (K) (c:ZMod q) (-(m:ZMod q))*
        Complex.exp (-(Real.pi:ℂ)/((t/y:ℝ):ℂ)*((m:ℝ)/(q:ℝ):ℂ)^2)*
          Complex.exp (2*Real.pi*I*m*((c:ℝ)*x/(q:ℝ)))) := by ring
  simp only [Complex.ofReal_div,Complex.ofReal_mul] at he ⊢
  simp_rw [he]
  rw [tsum_mul_left]
  push_cast
  ring

end DirichletWeylBound.BinaryPartialGaussianPoisson
