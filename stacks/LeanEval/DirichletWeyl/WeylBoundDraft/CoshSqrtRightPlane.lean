module
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshSqrtRightPlane
open Complex Set

lemma cosh_re (z : ℂ) : (Complex.cosh z).re=Real.cosh z.re*Real.cos z.im := by
  rw [Complex.cosh,Real.cosh_eq]
  simp only [Complex.div_ofNat_re,Complex.add_re,Complex.exp_re,Complex.neg_re,
    Complex.neg_im,Real.cos_neg]
  ring

lemma cosh_pos {z : ℂ} (hz : |z.im|<Real.pi/2) : 0<(Complex.cosh z).re := by
  rw [cosh_re]
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))

lemma cosh_nonzero {z : ℂ} (hz : |z.im|<Real.pi/2) : Complex.cosh z≠0 := by
  intro he
  have h:=cosh_pos hz
  simp [he] at h

lemma reciprocal_pos {z : ℂ} (hz : |z.im|<Real.pi/2) : 0<(1/Complex.cosh z).re := by
  rw [one_div,Complex.inv_re]
  exact div_pos (cosh_pos hz) (Complex.normSq_pos.mpr (cosh_nonzero hz))

lemma sqrt_real {z : ℂ} (hi : z.im=0) (hr : 0≤z.re) :
    Complex.sqrt z=(Real.sqrt z.re:ℂ) := by
  have he : z=(z.re:ℂ) := Complex.ext rfl hi
  rw [he,Complex.sqrt_eq_real_add_ite,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr,Complex.ofReal_re,Complex.ofReal_im]
  simp only [sub_self,zero_div,Real.sqrt_zero,ofReal_zero,mul_zero,zero_mul,add_zero]
  rw [show (z.re+z.re)/2=z.re by ring]

lemma sqrt_norm_sq {z : ℂ} (hi : z.im=0) (hr : 0≤z.re) :
    ‖Complex.sqrt z‖^2=z.re := by
  rw [sqrt_real hi hr,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr]

end DirichletWeylBound.CoshSqrtRightPlane
