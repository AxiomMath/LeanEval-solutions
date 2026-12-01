module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedPlusNormalization
open Complex

/-- Cancellation of the original common-seed square-root factor leaves precisely one
factor pi times the original positive modulus in the denominator. -/
lemma coefficient {s c : ℝ} (hs : 0<s) (hc : 0<c) (a b : ℂ) :
    a*((s:ℂ)⁻¹*(((s/c:ℝ):ℂ)/(Real.pi:ℂ)*b))=
      a/((Real.pi:ℂ)*(c:ℂ))*b := by
  have hs0 : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hc0 : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp0 : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end DirichletWeylBound.CommonSeedPlusNormalization
