module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinSpatialKernel

open Complex
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def denom (c d : ℝ) (p : Plane) : ℝ := (c*p.1+d)^2+(c*p.2)^2

def base (c d : ℝ) (s : ℂ) (p : Plane) : ℂ :=
  Complex.exp (s*((Real.log p.2-Real.log (denom c d p) : ℝ) : ℂ))

@[expose] def realGradient (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[expose] def gradient (a b : ℂ) : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

theorem realGradient_apply (a b : ℝ) (v : Plane) :
    realGradient a b v = a*v.1+b*v.2 := rfl

theorem gradient_apply (a b : ℂ) (v : Plane) :
    gradient a b v = (v.1 : ℂ)*a+(v.2 : ℂ)*b := by simp [gradient, real_smul]

def scoreX (c d : ℝ) (p : Plane) : ℝ := -2*c*(c*p.1+d)/denom c d p

def scoreY (c d : ℝ) (p : Plane) : ℝ := 1/p.2-2*c^2*p.2/denom c d p

def scoreXX (c d : ℝ) (p : Plane) : ℝ :=
  -2*c^2/denom c d p+4*c^2*(c*p.1+d)^2/(denom c d p)^2

def scoreXY (c d : ℝ) (p : Plane) : ℝ :=
  4*c^3*p.2*(c*p.1+d)/(denom c d p)^2

def scoreYY (c d : ℝ) (p : Plane) : ℝ :=
  -1/p.2^2-2*c^2/denom c d p+4*c^4*p.2^2/(denom c d p)^2

def dx (c d : ℝ) (s : ℂ) (p : Plane) : ℂ := s*(scoreX c d p : ℂ)*base c d s p

def dy (c d : ℝ) (s : ℂ) (p : Plane) : ℂ := s*(scoreY c d p : ℂ)*base c d s p

def dxx (c d : ℝ) (s : ℂ) (p : Plane) : ℂ :=
  (s*(scoreXX c d p : ℂ)+s^2*(scoreX c d p : ℂ)^2)*base c d s p

def dxy (c d : ℝ) (s : ℂ) (p : Plane) : ℂ :=
  (s*(scoreXY c d p : ℂ)+s^2*(scoreX c d p : ℂ)*(scoreY c d p : ℂ))*base c d s p

def dyy (c d : ℝ) (s : ℂ) (p : Plane) : ℂ :=
  (s*(scoreYY c d p : ℂ)+s^2*(scoreY c d p : ℂ)^2)*base c d s p

theorem hasFDerivAt_denom (c d : ℝ) (p : Plane) :
    HasFDerivAt (denom c d) (realGradient (2*c*(c*p.1+d)) (2*c^2*p.2)) p := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul c).add_const d).pow 2 |>.add
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul c).pow 2)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [realGradient]
  ring

theorem hasFDerivAt_logHeight (c d : ℝ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    HasFDerivAt (fun p : Plane => Real.log p.2-Real.log (denom c d p))
      (realGradient (scoreX c d p) (scoreY c d p)) p := by
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).log hy).sub ((hasFDerivAt_denom c d p).log hD)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [realGradient,scoreX,scoreY]
  ring

theorem hasFDerivAt_base (c d : ℝ) (s : ℂ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    HasFDerivAt (base c d s) (gradient (dx c d s p) (dy c d s p)) p := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p
    (hasFDerivAt_logHeight c d p hy hD)).const_mul s).cexp
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,realGradient,dx,dy,base,real_smul]
  ring

theorem hasFDerivAt_scoreX (c d : ℝ) (p : Plane) (hD : denom c d p ≠ 0) :
    HasFDerivAt (scoreX c d) (realGradient (scoreXX c d p) (scoreXY c d p)) p := by
  have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul c).add_const d).const_mul (-2*c)).mul
    ((hasDerivAt_inv hD).comp_hasFDerivAt p (hasFDerivAt_denom c d p))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [realGradient,scoreXX,scoreXY]
  field_simp
  ring

theorem hasFDerivAt_scoreY (c d : ℝ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    HasFDerivAt (scoreY c d) (realGradient (scoreXY c d p) (scoreYY c d p)) p := by
  have h := ((hasDerivAt_inv hy).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (2*c^2)).mul
      ((hasDerivAt_inv hD).comp_hasFDerivAt p (hasFDerivAt_denom c d p)))
  convert! h using 1
  · funext v; simp [scoreY,div_eq_mul_inv]
  apply ContinuousLinearMap.ext
  intro v
  simp [realGradient,scoreXY,scoreYY]
  field_simp
  ring

theorem hasFDerivAt_dx (c d : ℝ) (s : ℂ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    HasFDerivAt (dx c d s) (gradient (dxx c d s p) (dxy c d s p)) p := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p
    (hasFDerivAt_scoreX c d p hD)).const_mul s).mul (hasFDerivAt_base c d s p hy hD)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,realGradient,dx,dy,dxx,dxy,real_smul]
  ring

theorem hasFDerivAt_dy (c d : ℝ) (s : ℂ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    HasFDerivAt (dy c d s) (gradient (dxy c d s p) (dyy c d s p)) p := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p
    (hasFDerivAt_scoreY c d p hy hD)).const_mul s).mul (hasFDerivAt_base c d s p hy hD)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,realGradient,dx,dy,dxy,dyy,real_smul]
  ring

/-- The two elementary identities responsible for the hyperbolic eigenvalue. -/
theorem score_identities (c d : ℝ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    scoreXX c d p+scoreYY c d p = -1/p.2^2 ∧
      (scoreX c d p)^2+(scoreY c d p)^2 = 1/p.2^2 := by
  unfold scoreXX scoreYY scoreX scoreY
  constructor <;> field_simp <;> unfold denom <;> ring

/-- Negative hyperbolic Laplacian convention: -y^2 times the Euclidean second derivatives. -/
theorem base_eigenvalue (c d : ℝ) (s : ℂ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    -(p.2 : ℂ)^2*(dxx c d s p+dyy c d s p) = s*(1-s)*base c d s p := by
  obtain ⟨h1,h2⟩ := score_identities c d p hy hD
  have h1' : (scoreXX c d p : ℂ)+(scoreYY c d p : ℂ) = -1/(p.2 : ℂ)^2 := by exact_mod_cast h1
  have h2' : (scoreX c d p : ℂ)^2+(scoreY c d p : ℂ)^2 = 1/(p.2 : ℂ)^2 := by exact_mod_cast h2
  have hy' : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hy
  unfold dxx dyy
  calc
    _ = -(p.2 : ℂ)^2 * (s*((scoreXX c d p : ℂ)+(scoreYY c d p : ℂ))+
      s^2*((scoreX c d p : ℂ)^2+(scoreY c d p : ℂ)^2))*base c d s p := by ring
    _ = _ := by rw [h1',h2']; field_simp; ring

theorem denom_pos {c d : ℝ} (hrow : c ≠ 0 ∨ d ≠ 0) (p : Plane) (hy : 0 < p.2) :
    0 < denom c d p := by
  unfold denom
  rcases hrow with hc | hd
  · have h : 0 < (c*p.2)^2 := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
    nlinarith [sq_nonneg (c*p.1+d)]
  · by_cases hc : c = 0
    · simp [hc, sq_pos_of_ne_zero hd]
    · have h : 0 < (c*p.2)^2 := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
      nlinarith [sq_nonneg (c*p.1+d)]

/-- Identification with the literal positive real power in the Eisenstein summand. -/
theorem base_eq_cpow (c d : ℝ) (s : ℂ) (p : Plane) (hy : 0 < p.2)
    (hD : 0 < denom c d p) : base c d s p = ((p.2/denom c d p : ℝ) : ℂ)^s := by
  have hp : 0 < p.2/denom c d p := div_pos hy hD
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  rw [← Complex.ofReal_log hp.le, Real.log_div hy.ne' hD.ne']
  unfold base
  congr 1
  ring

theorem contDiffAt_base (c d : ℝ) (s : ℂ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) : ContDiffAt ℝ ∞ (base c d s) p := by
  have hD' : ContDiffAt ℝ ∞ (denom c d) p := by unfold denom; fun_prop
  have h := (contDiffAt_snd.log hy).sub (hD'.log hD)
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p h)).cexp

/-- Actual coordinate derivatives of any function with the displayed Frechet gradient. -/
theorem hasDerivAt_x {F : Plane → ℂ} {a b : ℂ} {p : Plane}
    (h : HasFDerivAt F (gradient a b) p) :
    HasDerivAt (fun x : ℝ => F (x,p.2)) a p.1 := by
  have H := h.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  simpa only [gradient_apply, Function.comp_apply, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, zero_add] using! H

theorem hasDerivAt_y {F : Plane → ℂ} {a b : ℂ} {p : Plane}
    (h : HasFDerivAt F (gradient a b) p) :
    HasDerivAt (fun y : ℝ => F (p.1,y)) b p.2 := by
  have H := h.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simpa only [gradient_apply, Function.comp_apply, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, zero_add] using! H

end DirichletWeylBound.EisensteinSpatialKernel
