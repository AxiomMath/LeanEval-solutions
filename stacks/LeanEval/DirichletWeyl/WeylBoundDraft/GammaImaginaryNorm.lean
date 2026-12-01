module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaImaginaryNorm
open Complex

/-- The exact positive half-line Gamma normalization used in Eisenstein densities. -/
theorem norm_sq_half (t : ℝ) :
    ‖Gamma ((1/2:ℂ)+I*t)‖^2=Real.pi/Real.cosh (Real.pi*t) := by
  have h := Complex.Gamma_mul_Gamma_one_sub ((1/2:ℂ)+I*t)
  have hc : 1-((1/2:ℂ)+I*t)=starRingEnd ℂ ((1/2:ℂ)+I*t) := by
    apply Complex.ext <;> simp
    ring
  have hs : Complex.sin (Real.pi*((1/2:ℂ)+I*t))=(Real.cosh (Real.pi*t):ℂ) := by
    rw [show (Real.pi:ℂ)*((1/2:ℂ)+I*t)=(Real.pi:ℂ)/2+((Real.pi:ℂ)*t)*I by ring,
      Complex.sin_add,Complex.cos_mul_I]
    simp [←Complex.ofReal_mul,←Complex.ofReal_cosh]
  rw [hc,Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,hs] at h
  exact_mod_cast h

/-- The exact imaginary-axis Gamma normalization used in the KL spectral measure. -/
theorem norm_sq_imaginary {t : ℝ} (ht : 0<t) :
    ‖Gamma (I*t)‖^2=Real.pi/(t*Real.sinh (Real.pi*t)) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (I*t)
  have hz : -(I*(t:ℂ))≠0 := neg_ne_zero.mpr (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hc : -(I*(t:ℂ))=starRingEnd ℂ (I*t) := by simp
  have hs : Complex.sin ((Real.pi:ℂ)*(I*t))=(Real.sinh (Real.pi*t):ℂ)*I := by
    rw [show (Real.pi:ℂ)*(I*t)=((Real.pi:ℂ)*t)*I by ring,Complex.sin_mul_I]
    rw [←Complex.ofReal_mul,←Complex.ofReal_sinh]
  rw [show 1-I*(t:ℂ)=-(I*(t:ℂ))+1 by ring,Complex.Gamma_add_one _ hz,hc,Complex.Gamma_conj,hs] at h
  have hp : 0<Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hmul : Gamma (I*(t:ℂ))*(starRingEnd ℂ (I*t)*starRingEnd ℂ (Gamma (I*t)))=
      -(I*(t:ℂ))*(‖Gamma (I*t)‖^2:ℝ) := by
    rw [←hc,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    ring
  rw [hmul] at h
  have hsC : (Real.sinh (Real.pi*t):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hh : (‖Gamma (I*t)‖^2:ℂ)=(Real.pi:ℂ)/((t:ℂ)*Real.sinh (Real.pi*t)) := by
    apply (eq_div_iff (mul_ne_zero htC hsC)).mpr
    have h' := (eq_div_iff (mul_ne_zero hsC I_ne_zero)).mp h
    convert h' using 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  exact_mod_cast hh

end DirichletWeylBound.GammaImaginaryNorm
