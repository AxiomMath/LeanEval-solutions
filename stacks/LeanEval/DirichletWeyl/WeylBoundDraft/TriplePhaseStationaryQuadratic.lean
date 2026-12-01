module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryAbel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryMap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter Real
open scoped Topology FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TriplePhaseStationaryQuadratic
open TriplePhaseStationaryGaussian TriplePhaseStationaryAbel
open CoshStationaryPhase (abelParameter)
open TriplePhaseStationaryMap (quadratic)

def rates (s x : ℝ) : Fin 3 → ℝ := ![-s*x,s*x,-s*x]

lemma factor_negative {x : ℝ} (hx : 0<x) :
    CoshStationaryPhase.gaussianFactor (abelParameter 0 (-x))=
      (Real.sqrt (2*Real.pi/x) : ℂ)*Complex.exp (-I*Real.pi/4) := by
  have ha : 0<2*Real.pi/x := by positivity
  have hr : (Real.pi : ℂ)/abelParameter 0 (-x)=(2*Real.pi/x : ℝ)*(-I) := by
    rw [boundary_ratio (neg_ne_zero.mpr hx.ne')]
    push_cast
    ring
  rw [CoshStationaryPhase.gaussianFactor,hr,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (neg_ne_zero.mpr I_ne_zero)),
    Complex.log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero),Complex.log_neg_I]
  have he : ((Real.log (2*Real.pi/x) : ℂ)+ -((Real.pi : ℂ)/2)*I)*(1/2 : ℂ)=
      (Real.log (2*Real.pi/x) : ℂ)/2+ -I*Real.pi/4 := by ring
  rw [he,Complex.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ha,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma rates_ne {s x : ℝ} (hs : s^2=1) (hx : 0<x) : ∀ i, rates s x i≠0 := by
  have h := TriplePhaseGeometry.sign_ne_zero hs
  intro i
  fin_cases i <;> dsimp [rates] <;> exact mul_ne_zero (by simpa using h) hx.ne'

lemma factor_rates {s x : ℝ} (hs : s^2=1) (hx : 0<x) :
    factor (parameters 0 (rates s x))=(Real.sqrt (2*Real.pi/x) : ℂ)^3*Complex.exp (-I*s*Real.pi/4) := by
  have hpair : Complex.exp (-I*Real.pi/4)*Complex.exp (I*Real.pi/4)=1 := by
    rw [← Complex.exp_add,show (-I*(Real.pi : ℂ)/4)+I*Real.pi/4=0 by ring,Complex.exp_zero]
  have halg (r A B : ℂ) (h : A*B=1) : (r*A)*(r*B)*(r*A)=r^3*A := by
    calc
      _ = r^3*(A*B)*A := by ring
      _ = _ := by rw [h];ring
  simp only [factor,parameters,Fin.prod_univ_three]
  change CoshStationaryPhase.gaussianFactor (abelParameter 0 (-s*x))*
    CoshStationaryPhase.gaussianFactor (abelParameter 0 (s*x))*
    CoshStationaryPhase.gaussianFactor (abelParameter 0 (-s*x))=_
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp only [one_mul,neg_one_mul,Complex.ofReal_one,mul_one,
      CoshStationaryPhase.gaussianFactor_boundary hx,factor_negative hx]
    exact halg _ _ _ hpair
  · simp only [neg_neg,neg_one_mul,one_mul,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,
      CoshStationaryPhase.gaussianFactor_boundary hx,factor_negative hx]
    simpa only [neg_neg] using halg (Real.sqrt (2*Real.pi/x) : ℂ)
      (Complex.exp (I*Real.pi/4)) (Complex.exp (-I*Real.pi/4)) (by rw [mul_comm];exact hpair)

lemma gaussian_rates (s x : ℝ) (u : Vector) :
    gaussian (parameters 0 (rates s x)) u=Complex.exp (I*((x*quadratic s u/2 : ℝ) : ℂ)) := by
  simp only [gaussian,parameters,Fin.prod_univ_three]
  change CoshStationaryPhase.gaussian (abelParameter 0 (-s*x)) (u 0)*
    CoshStationaryPhase.gaussian (abelParameter 0 (s*x)) (u 1)*
    CoshStationaryPhase.gaussian (abelParameter 0 (-s*x)) (u 2)=_
  rw [CoshStationaryPhase.gaussian_boundary,CoshStationaryPhase.gaussian_boundary,CoshStationaryPhase.gaussian_boundary,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold quadratic
  push_cast
  ring

lemma single_dual_boundary (r ξ : ℝ) : CoshStationaryPhase.dualGaussian (abelParameter 0 r) ξ=
    Complex.exp (-2*(Real.pi : ℂ)^2*I*ξ^2/r) := by
  unfold CoshStationaryPhase.dualGaussian abelParameter
  congr 1
  simp only [Complex.ofReal_zero,zero_sub]
  field_simp
  simp [I_sq]
  ring

lemma dual_rates {s : ℝ} (hs : s^2=1) (x : ℝ) (ξ : Vector) :
    dual (parameters 0 (rates s x)) ξ=Complex.exp (I*((-2*Real.pi^2/x*quadratic s ξ : ℝ) : ℂ)) := by
  simp only [dual,parameters,Fin.prod_univ_three]
  change CoshStationaryPhase.dualGaussian (abelParameter 0 (-s*x)) (ξ 0)*
    CoshStationaryPhase.dualGaussian (abelParameter 0 (s*x)) (ξ 1)*
    CoshStationaryPhase.dualGaussian (abelParameter 0 (-s*x)) (ξ 2)=_
  rw [single_dual_boundary,single_dual_boundary,single_dual_boundary,← Complex.exp_add,← Complex.exp_add]
  congr 1
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> unfold quadratic <;> push_cast <;> ring

/-- Exact signed three-dimensional quadratic Fourier identity, with the signature -s. -/
theorem stationary_identity (H : SchwartzMap Vector ℂ) {s x : ℝ} (hs : s^2=1) (hx : 0<x) :
    (∫ u : Vector, H u*Complex.exp (I*((x*quadratic s u/2 : ℝ) : ℂ)))=
      (Real.sqrt (2*Real.pi/x) : ℂ)^3*Complex.exp (-I*s*Real.pi/4)*
        ∫ ξ : Vector, (𝓕 H) ξ*Complex.exp (I*((-2*Real.pi^2/x*quadratic s ξ : ℝ) : ℂ)) := by
  simpa only [gaussian_rates,factor_rates hs hx,dual_rates hs] using stationary_boundary H (rates_ne hs hx)

end DirichletWeylBound.TriplePhaseStationaryQuadratic
