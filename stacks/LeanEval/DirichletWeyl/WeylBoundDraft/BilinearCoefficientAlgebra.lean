module
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BilinearCoefficientAlgebra
open Complex
open scoped ComplexConjugate

/-- A common complex coefficient in a true sesquilinear product contributes its squared norm. -/
lemma common_factor (a x y : ℂ) : (a*x)*conj (a*y)=(‖a‖^2:ℝ)*(x*conj y) := by
  rw [map_mul]
  have h : ((‖a‖^2:ℝ):ℂ)=a*conj a := by rw [Complex.mul_conj']; norm_cast
  rw [h]
  ring

/-- The literal Fourier scalar and common Bessel transform give their genuine harmonic factor. -/
lemma fourier_factor (ρ K x y : ℂ) :
    (conj ρ*K*x)*conj (conj ρ*K*y)=((‖ρ‖^2*‖K‖^2:ℝ):ℂ)*(x*conj y) := by
  rw [common_factor,norm_mul,norm_conj,mul_pow]

end DirichletWeylBound.BilinearCoefficientAlgebra
