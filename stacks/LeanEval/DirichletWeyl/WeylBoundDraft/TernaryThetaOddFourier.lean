module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFourierInversion
import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianLinearMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddFourier
open UpperHalfPlane MeasureTheory Complex TernaryThetaOddSchwartz TernaryThetaDiagonal
open TernaryThetaFourierIntegral TernaryThetaFourierInversion TernaryThetaPartialDerivatives

lemma negative_diagonal (z : ℍ) (w : Fin 3 → ℝ) : negative z w=2*diagonal z w 2 := by
  simp [negative_formula,diagonal]
  ring

lemma negative_coordinates (z : ℍ) (s : Fin 3 → ℝ) :
    negative z (TernaryThetaDiagonal.coordinates z s)=2*s 2 := by
  rw [negative_diagonal,coordinates_apply,diagonal_undiagonal]

/-- Literal polar Fourier integrand of the odd Schwartz vector. -/
def integrand (z τ : ℍ) (t w : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((-2*Real.pi*TernaryThetaPolar.polar w t:ℝ):ℂ)*Complex.I)*test z τ w

def transform (z τ : ℍ) (t : Fin 3 → ℝ) : ℂ := ∫w,integrand z τ t w

lemma integrand_eq (z τ : ℍ) (t w : Fin 3 → ℝ) :
    integrand z τ t w=(negative z w:ℂ)*TernaryThetaFourierIntegral.integrand z τ t w := by
  simp only [integrand,test_apply,TernaryThetaFourierIntegral.integrand]
  ring

def separated (z τ : ℍ) (t : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) : ℂ :=
  (if i=2 then (x:ℂ) else 1)*Complex.exp (-coefficient τ i*(x:ℂ)^2+linearCoefficient z t i*(x:ℂ))

lemma integrand_coordinates (z τ : ℍ) (t s : Fin 3 → ℝ) :
    integrand z τ t (TernaryThetaDiagonal.coordinates z s)=2*∏i,separated z τ t i (s i) := by
  rw [integrand_eq,negative_coordinates,TernaryThetaFourierIntegral.integrand_coordinates]
  have he : -(∑i,coefficient τ i*(s i:ℂ)^2)+∑i,linearCoefficient z t i*(s i:ℂ)=
      ∑i,(-coefficient τ i*(s i:ℂ)^2+linearCoefficient z t i*(s i:ℂ)) := by
    rw [Finset.sum_add_distrib]
    simp only [neg_mul,Finset.sum_neg_distrib]
  rw [he,Complex.exp_sum]
  simp [separated,Fin.prod_univ_three]
  ring

lemma zeroth {a : ℂ} (ha : 0<a.re) (b : ℂ) :
    (∫x : ℝ,Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ)))=
      ((Real.pi:ℂ)/a)^(1/2:ℂ)*Complex.exp (b^2/(4*a)) := by
  simpa [div_neg,neg_div] using integral_cexp_quadratic (show (-a).re<0 by simpa using ha) b 0

lemma separated_integral (z τ : ℍ) (t : Fin 3 → ℝ) (i : Fin 3) :
    (∫x : ℝ,separated z τ t i x)=
      (if i=2 then linearCoefficient z t i/(2*coefficient τ i) else 1)*
        (((Real.pi:ℂ)/coefficient τ i)^(1/2:ℂ)*
          Complex.exp ((linearCoefficient z t i)^2/(4*coefficient τ i))) := by
  by_cases hi : i=2
  · simp only [separated,hi,ite_true]
    rw [GaussianLinearMoment.first (coefficient_re_pos τ 2)]
    ring
  · simp only [separated,hi,ite_false,one_mul]
    exact zeroth (coefficient_re_pos τ i) _

lemma transform_ratio (z τ : ℍ) (t : Fin 3 → ℝ) :
    transform z τ t=(linearCoefficient z t 2/coefficient τ 2)*TernaryThetaFourierIntegral.transform z τ t := by
  rw [transform,TernaryThetaFourierIntegral.integral_coordinates z]
  simp_rw [integrand_coordinates]
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (separated z τ t)]
  simp_rw [separated_integral]
  rw [TernaryThetaFourierIntegral.transform_formula]
  simp only [Fin.prod_univ_three]
  have h12 : ¬ ((1:Fin 3) = 2) := by decide
  have h02 : ¬ ((0:Fin 3) = 2) := by decide
  norm_num
  try simp only [h12, h02, if_false, if_true]
  try ring

lemma linear_ratio (z τ : ℍ) (t : Fin 3 → ℝ) :
    linearCoefficient z t 2/coefficient τ 2=(negative z t:ℂ)/star (τ:ℂ) := by
  rw [coefficient_two,negative_diagonal]
  simp [linearCoefficient]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

/-- Genuine odd polar Fourier inversion, retaining the principal Gaussian branch and bar-tau factor. -/
lemma transform_inverted (z τ : ℍ) (t : Fin 3 → ℝ) :
    transform z τ t=(factor τ/star (τ:ℂ))*test z (inverted τ) t := by
  rw [transform_ratio,linear_ratio,TernaryThetaFourierInversion.transform_inverted,test_apply]
  ring

end DirichletWeylBound.TernaryThetaOddFourier
