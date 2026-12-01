module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPartialDerivatives

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaFourierIntegral
open UpperHalfPlane TernaryThetaDiagonal TernaryThetaPolar TernaryThetaPartialDerivatives
open MeasureTheory Complex

/-- Exact two positive and one negative Gaussian coefficients. -/
def coefficient (τ : ℍ) : Fin 3→ℂ :=
  ![2*Real.pi*((τ.im:ℂ)-Complex.I*τ.re),
    2*Real.pi*((τ.im:ℂ)-Complex.I*τ.re),
    2*Real.pi*((τ.im:ℂ)+Complex.I*τ.re)]

lemma coefficient_re (τ : ℍ) (i : Fin 3) : (coefficient τ i).re=2*Real.pi*τ.im := by
  fin_cases i <;> simp [coefficient]

lemma coefficient_re_pos (τ : ℍ) (i : Fin 3) : 0<(coefficient τ i).re := by
  rw [coefficient_re]
  positivity

/-- Linear oscillation after the actual signature coordinate change. -/
def linearCoefficient (z : ℍ) (t : Fin 3→ℝ) : Fin 3→ℂ :=
  ![-4*Real.pi*Complex.I*diagonal z t 0,-4*Real.pi*Complex.I*diagonal z t 1,
    4*Real.pi*Complex.I*diagonal z t 2]

/-- Fourier analysis with respect to the actual polar pairing and ambient product Lebesgue measure. -/
def integrand (z τ : ℍ) (t w : Fin 3→ℝ) : ℂ :=
  Complex.exp (((-2*Real.pi*polar w t:ℝ):ℂ)*Complex.I)*scalarTerm z τ.re τ.im w

def transform (z τ : ℍ) (t : Fin 3→ℝ) : ℂ := ∫w,integrand z τ t w

lemma integrand_coordinates (z τ : ℍ) (t s : Fin 3→ℝ) :
    integrand z τ t (coordinates z s)=Complex.exp
      (-∑i,coefficient τ i*(s i:ℂ)^2+∑i,linearCoefficient z t i*(s i:ℂ)) := by
  unfold integrand scalarTerm uFactor vFactor
  rw [TernaryThetaDiagonal.quadratic_coordinates_apply,
    TernaryThetaDiagonal.majorant_coordinates_apply,polar_coordinates_apply,←Complex.exp_add]
  congr 1
  simp [coefficient,linearCoefficient,Fin.sum_univ_succ]
  ring

lemma map_coordinates_volume (z : ℍ) :
    Measure.map (coordinates z) volume=ENNReal.ofReal (1/2:ℝ) • (volume : Measure (Fin 3→ℝ)) := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3→ℝ))
    (f:=(coordinates z).toLinearMap) (by rw [coordinates_det];norm_num)
  simpa only [LinearEquiv.coe_coe,coordinates_det,show |(-2:ℝ)⁻¹|=1/2 by norm_num] using h

/-- Actual change of variables; the factor two is the absolute Jacobian. -/
lemma integral_coordinates (z : ℍ) (f : (Fin 3→ℝ)→ℂ) :
    (∫w,f w)=2*(∫s,f (coordinates z s)) := by
  let H := (coordinates z).toContinuousLinearEquiv.toHomeomorph
  have h := H.measurableEmbedding.integral_map (μ:=(volume : Measure (Fin 3→ℝ))) f
  change (∫w,f w ∂Measure.map (coordinates z) volume)=∫s,f (coordinates z s) at h
  rw [map_coordinates_volume,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at h
  change ((1/2:ℝ):ℂ)*(∫w,f w)=∫s,f (coordinates z s) at h
  rw [←h]
  push_cast
  ring

/-- Evaluated actual Gaussian Fourier integral, retaining all signature, determinant and branch factors. -/
lemma transform_formula (z τ : ℍ) (t : Fin 3→ℝ) :
    transform z τ t=2*∏i : Fin 3,
      ((Real.pi:ℂ)/coefficient τ i)^(1/2:ℂ)*
        Complex.exp ((linearCoefficient z t i)^2/(4*coefficient τ i)) := by
  rw [transform,integral_coordinates z]
  simp_rw [integrand_coordinates]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (coefficient_re_pos τ)]

end DirichletWeylBound.TernaryThetaFourierIntegral
