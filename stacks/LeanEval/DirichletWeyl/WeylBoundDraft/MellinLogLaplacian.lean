module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MellinLogLaplacian
open Complex
open scoped ContDiff

/-- The actual logarithmic change of coordinates, normalized for ordinary dy and dr. -/
@[expose] def lift (f : ℝ → ℂ) (r : ℝ) : ℂ := (Real.exp (r/2) : ℂ)*f (Real.exp r)

/-- The positive-height operator after writing the vertical Poincare seed as y f(y). -/
@[expose] def vertical (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(y:ℂ)^2*deriv (deriv f) y-2*(y:ℂ)*deriv f y

lemma hasDerivAt_lift {f : ℝ → ℂ} {r : ℝ} {df : ℂ}
    (hf : HasDerivAt f df (Real.exp r)) :
    HasDerivAt (lift f)
      ((Real.exp (r/2):ℂ)*((1/2:ℂ)*f (Real.exp r)+(Real.exp r:ℂ)*df)) r := by
  have he := ((Real.hasDerivAt_exp (r/2)).comp r ((hasDerivAt_id r).div_const 2)).ofReal_comp
  have hd := hf.scomp r (Real.hasDerivAt_exp r)
  refine (he.mul hd).congr_deriv ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.real_smul,Function.comp_apply,id_eq,Pi.add_apply,Pi.mul_apply]
  ring

lemma deriv_lift {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    deriv (lift f) = fun r =>
      (Real.exp (r/2):ℂ)*((1/2:ℂ)*f (Real.exp r)+(Real.exp r:ℂ)*deriv f (Real.exp r)) := by
  funext r
  exact (hasDerivAt_lift (hf (Real.exp r)).hasDerivAt).deriv

lemma hasDerivAt_deriv_lift {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (r : ℝ) :
    HasDerivAt (deriv (lift f))
      ((Real.exp (r/2):ℂ)*((1/4:ℂ)*f (Real.exp r)+
        2*(Real.exp r:ℂ)*deriv f (Real.exp r)+
        (Real.exp r:ℂ)^2*deriv (deriv f) (Real.exp r))) r := by
  rw [deriv_lift hf]
  have he := ((Real.hasDerivAt_exp (r/2)).comp r ((hasDerivAt_id r).div_const 2)).ofReal_comp
  have hy := (Real.hasDerivAt_exp r).ofReal_comp
  have h0 := (hf (Real.exp r)).hasDerivAt.scomp r (Real.hasDerivAt_exp r)
  have h1 := (hdf (Real.exp r)).hasDerivAt.scomp r (Real.hasDerivAt_exp r)
  refine (he.mul ((h0.const_mul (1/2:ℂ)).add (hy.mul h1))).congr_deriv ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.real_smul,Function.comp_apply,id_eq,Pi.add_apply,Pi.mul_apply]
  ring

lemma deriv_height_mul {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    deriv (fun y : ℝ => (y:ℂ)*f y) = fun y => f y+(y:ℂ)*deriv f y := by
  funext y
  have hd : HasDerivAt (fun z : ℝ => (z:ℂ)*f z)
      (f y+(y:ℂ)*deriv f y) y := by
    refine (((hasDerivAt_id y).ofReal_comp).mul (hf y).hasDerivAt).congr_deriv ?_
    simp
  exact hd.deriv

lemma vertical_eq {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (y : ℝ) :
    vertical f y = -(y:ℂ)*deriv (deriv (fun z : ℝ => (z:ℂ)*f z)) y := by
  rw [deriv_height_mul hf]
  have hd : HasDerivAt (fun z : ℝ => f z+(z:ℂ)*deriv f z)
      (2*deriv f y+(y:ℂ)*deriv (deriv f) y) y := by
    refine ((hf y).hasDerivAt.add
      (((hasDerivAt_id y).ofReal_comp).mul (hdf y).hasDerivAt)).congr_deriv ?_
    simp only [Complex.ofReal_one,one_mul,id_eq]
    ring
  rw [hd.deriv]
  simp only [vertical]
  ring

/-- Pointwise conjugation of the actual vertical operator to the free one-dimensional Laplacian. -/
theorem conjugacy {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (r : ℝ) :
    lift (vertical f) r = -deriv (deriv (lift f)) r+(1/4:ℂ)*lift f r := by
  rw [(hasDerivAt_deriv_lift hf hdf r).deriv]
  simp only [lift,vertical]
  ring

lemma conjugacy_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    lift (vertical f) r = -deriv (deriv (lift f)) r+(1/4:ℂ)*lift f r :=
  conjugacy (hf.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) r

end DirichletWeylBound.MellinLogLaplacian
