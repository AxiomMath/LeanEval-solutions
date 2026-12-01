module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticLogMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalDomain
public import Mathlib.Analysis.Fourier.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticLogFourier
open Complex MeasureTheory Set QuadraticLogMoment EisensteinCriticalDomain
open scoped FourierTransform ComplexConjugate

lemma conjugate_height (x t : ℝ) :
    conj ((Real.exp x:ℂ)^(criticalPoint t))=
      (Real.exp (x/2):ℂ)*Complex.exp (-I*(t:ℂ)*(x:ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero x)),
    ←Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp,←Complex.exp_conj,
    Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  simp only [criticalPoint,map_mul,map_add,map_div₀,map_one,map_ofNat,conj_ofReal,conj_I]
  push_cast
  ring

lemma transformed_kernel (g : ℝ → ℂ) (x t : ℝ) :
    Real.exp x • (profile g (Real.exp x)/(Real.exp x:ℂ)^2*
      conj ((Real.exp x:ℂ)^(criticalPoint t)))=
      Complex.exp (-I*(t:ℂ)*(x:ℂ))*g x := by
  rw [Complex.real_smul,profile_pos g (Real.exp_pos x),Real.log_exp,conjugate_height]
  have hs : Real.sqrt (Real.exp x)=Real.exp (x/2) := by
    rw [Real.sqrt_eq_rpow,←Real.exp_mul]
    congr 1
    ring
  rw [hs]
  have he : (Real.exp (x/2):ℂ)^2=(Real.exp x:ℂ) := by
    rw [←Complex.ofReal_pow,LogarithmicL2Functions.weight_sq]
  rw [←he]
  field_simp [ofReal_ne_zero.mpr (Real.exp_ne_zero (x/2))]

lemma integrable_phase (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g⊆Icc a b) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-I*(t:ℂ)*(x:ℂ))*g x) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).mul_left

/-- Exact Fourier convention of the ordinary logarithmic compact profile. -/
lemma integral_phase (g : ℝ → ℂ) (ξ : ℝ) :
    (∫ x : ℝ,Complex.exp (-I*((2*Real.pi*ξ:ℝ):ℂ)*(x:ℂ))*g x)=𝓕 g ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring)

/-- Both critical height powers, with the actual reflected coefficient and all Fourier signs. -/
theorem two_power_integral (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g⊆Icc a b) (ξ : ℝ) (S : ℂ) :
    (∫ y : ℝ in Ioi 0, profile g y/(y:ℂ)^2*
      conj ((y:ℂ)^(criticalPoint (2*Real.pi*ξ))+S*(y:ℂ)^(1-criticalPoint (2*Real.pi*ξ))))=
      𝓕 g ξ+conj S*𝓕 g (-ξ) := by
  rw [←MeasureTheory.integral_comp_exp]
  have he : ∀ x : ℝ, Real.exp x • (profile g (Real.exp x)/(Real.exp x:ℂ)^2*
      conj ((Real.exp x:ℂ)^(criticalPoint (2*Real.pi*ξ))+
        S*(Real.exp x:ℂ)^(1-criticalPoint (2*Real.pi*ξ))))=
        Complex.exp (-I*((2*Real.pi*ξ:ℝ):ℂ)*(x:ℂ))*g x+
          conj S*(Complex.exp (-I*((2*Real.pi*(-ξ):ℝ):ℂ)*(x:ℂ))*g x) := by
    intro x
    rw [show 1-criticalPoint (2*Real.pi*ξ)=criticalPoint (2*Real.pi*(-ξ)) by
      unfold criticalPoint;push_cast;ring]
    rw [map_add,map_mul,mul_add,smul_add]
    have hmul : Real.exp x • (profile g (Real.exp x)/(Real.exp x:ℂ)^2*
        (conj S*conj ((Real.exp x:ℂ)^criticalPoint (2*Real.pi*(-ξ)))))=
        conj S*(Real.exp x • (profile g (Real.exp x)/(Real.exp x:ℂ)^2*
          conj ((Real.exp x:ℂ)^criticalPoint (2*Real.pi*(-ξ))))) := by
      simp only [Complex.real_smul];ring
    rw [hmul,transformed_kernel,transformed_kernel]
  simp_rw [he]
  rw [integral_add (integrable_phase g hg hs _) ((integrable_phase g hg hs _).const_mul _),
    integral_const_mul,integral_phase,integral_phase]

end DirichletWeylBound.QuadraticLogFourier
