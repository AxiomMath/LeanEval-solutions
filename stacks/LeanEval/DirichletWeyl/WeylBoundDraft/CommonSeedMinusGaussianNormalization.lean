module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusGaussianFubini
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactKLSpectralProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveLogarithmicScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonSeedMinusGaussianNormalization
open Complex MeasureTheory Set MacdonaldProductCoordinates CommonSeedMinusGaussianFubini
open OriginalCompactKLSpectralProduct PositiveWeightedL2Core
open scoped ComplexConjugate

lemma sqrt_factor {p y z : ℝ} (hp : 0<p) (hy : 0<y) (hz : 0<z) :
    Real.sqrt (Real.pi/((4*Real.pi)^2*p*z/y))=
      (Real.sqrt (Real.pi/p)/(4*Real.pi))*(Real.sqrt y/Real.sqrt z) := by
  have he : Real.pi/((4*Real.pi)^2*p*z/y)= (Real.pi/p)*(y/z)/(4*Real.pi)^2 := by
    field_simp
  rw [he,Real.sqrt_div (mul_nonneg (div_nonneg Real.pi_pos.le hp.le) (div_nonneg hy.le hz.le)),
    Real.sqrt_mul (div_nonneg Real.pi_pos.le hp.le),Real.sqrt_div hy.le,
    Real.sqrt_sq_eq_abs,abs_of_pos (show 0<4*Real.pi by positivity)]
  ring

lemma exponential_factor {p y z : ℝ} (hp : 0<p) (hy : 0<y) (hz : 0<z) :
    Real.exp (-((4*Real.pi)^2*p)*y*z)*
      Real.exp (-(2*Real.pi*(1-z/y))^2/(4*(((4*Real.pi)^2*p)*z/y)))=
        Real.exp (1/(8*p))*weight (2*Real.pi*y) (2*Real.pi*z) (1/(8*p)) := by
  unfold weight
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  field_simp
  ring

lemma heightKernel_eq {p y z : ℝ} (hp : 0<p) (hy : 0<y) (hz : 0<z) (φ ψ : ℝ → ℂ) :
    heightKernel φ ψ ((4*Real.pi)^2*p) y z=
      (((Real.sqrt (Real.pi/p)/(4*Real.pi))*Real.exp (1/(8*p))):ℝ)*
        ((φ y/(Real.sqrt y:ℂ))*(conj (ψ z)/(Real.sqrt z:ℂ))*
          (weight (2*Real.pi*y) (2*Real.pi*z) (1/(8*p)):ℂ)/(y:ℂ)/(z:ℂ)) := by
  have hs : (Real.sqrt y:ℂ)^2=(y:ℂ) := by exact_mod_cast Real.sq_sqrt hy.le
  have hy0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hz0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hsy := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  unfold heightKernel
  rw [Complex.ofReal_mul]
  rw [show φ y*conj (ψ z)/(y:ℂ)^2*(Real.exp (-((4*Real.pi)^2*p)*y*z):ℂ)*
      ((Real.sqrt (Real.pi/((4*Real.pi)^2*p*z/y)):ℂ)*
      (Real.exp (-(2*Real.pi*(1-z/y))^2/(4*(((4*Real.pi)^2*p)*z/y))):ℂ))=
      (φ y*conj (ψ z)/(y:ℂ)^2)*
      ((Real.exp (-((4*Real.pi)^2*p)*y*z)*
      Real.exp (-(2*Real.pi*(1-z/y))^2/(4*(((4*Real.pi)^2*p)*z/y)))):ℝ)*
      (Real.sqrt (Real.pi/((4*Real.pi)^2*p*z/y)):ℂ) by push_cast; ring]
  rw [exponential_factor hp hy hz,sqrt_factor hp hy hz]
  push_cast
  field_simp
  rw [hs]
  ring

lemma core_value (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) {y : ℝ} (hy : 0<y) :
    extend (spatialCore φ hφ ha hs) (2*Real.pi*y)=φ y/(Real.sqrt y:ℂ) := by
  rw [extend_apply (spatialCore φ hφ ha hs) ⟨_,mul_pos (by positivity) hy⟩]
  change φ ((2*Real.pi*y)/(2*Real.pi))/(Real.sqrt ((2*Real.pi*y)/(2*Real.pi)):ℂ)=_
  rw [mul_div_cancel_left₀ y (show (2*Real.pi:ℝ)≠0 by positivity)]

/-- Fully normalized physical Gaussian transform expressed through the actual tested Macdonald kernel. -/
theorem gaussian_transform (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    (∫X : ℝ in Ioi 0,(Real.exp (-((4*Real.pi)^2*p)*X^2):ℂ)*
      CommonSeedMinusKernel.value φ ψ X/(X:ℂ))=
      (1/2:ℂ)*(((Real.sqrt (Real.pi/p)/(4*Real.pi)*Real.exp (1/(8*p))):ℝ):ℂ)*
        TestedMacdonaldProduct.spatial (spatialCore φ hφ ha hφs) (spatialCore ψ hψ hc hψs) (1/(8*p)) := by
  rw [CommonSeedMinusGaussianFubini.gaussian_transform φ ψ hφ hψ ha hc (by positivity) hφs hψs,
    PositiveLogarithmicScaling.tested_scaled _ _ _ (show 0<2*Real.pi by positivity),mul_assoc]
  congr 1
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  dsimp only
  rw [←integral_div,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [core_value φ hφ ha hφs hy,core_value ψ hψ hc hψs hz,map_div₀,conj_ofReal]
  exact heightKernel_eq hp hy hz φ ψ

end DirichletWeylBound.CommonSeedMinusGaussianNormalization
