module
import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedGaussianIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedGaussianCoordinates
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedGaussianFubini
open Complex MeasureTheory Set CommonSeedGaussianCoordinates
open scoped ComplexConjugate

/-- Product measure for the literal height/horizontal variables. -/
abbrev geometricMeasure : Measure (ℝ×ℝ) := (volume.restrict (Ioi 0)).prod volume

lemma ae_height_pos : ∀ᵐ w : ℝ×ℝ ∂geometricMeasure, 0<w.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact ae_of_all _ (fun _ => hy)

lemma integrable_squared (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    Integrable (fun w : ℝ×(ℝ×ℝ) => squared φ ψ p w.2.1 w.2.2 w.1/(w.1:ℂ))
      ((volume.restrict (Ioi 0)).prod geometricMeasure) :=
  (CommonSeedGaussianIntegrability.integrable_squared φ ψ hφ hψ ha hc hp hφs hψs).mono_measure
    (Measure.prod_mono Measure.restrict_le_self (Measure.prod_mono Measure.restrict_le_self le_rfl))

/-- Absolute three-variable integrability of the Gaussian transform of the literal U integrand. -/
theorem integrable_original (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    Integrable (fun w : ℝ×(ℝ×ℝ) => (Real.exp (-p*w.1^2):ℂ)*
      CommonSeedUniversalKernel.integrand φ ψ w.1 w.2.1 w.2.2/(w.1:ℂ))
      ((volume.restrict (Ioi 0)).prod geometricMeasure) := by
  have hi := integrable_squared φ ψ hφ hψ ha hc hp hφs hψs
  have hm : Measurable (fun w : ℝ×(ℝ×ℝ) => (Real.exp (-p*w.1^2):ℂ)*
      CommonSeedUniversalKernel.integrand φ ψ w.1 w.2.1 w.2.2/(w.1:ℂ)) := by
    unfold CommonSeedUniversalKernel.integrand
    fun_prop
  have hmi : Measurable (fun w : ℝ×(ℝ×ℝ) => squared φ ψ p w.2.1 w.2.2 w.1/(w.1:ℂ)) := by
    unfold squared
    fun_prop
  have hh := (integrable_prod_iff' hmi.aestronglyMeasurable).mp hi
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_height_pos,hh.1] with w hw hiw
    exact (integrable_X_iff φ ψ p w.2 hw).mpr hiw
  · apply (hh.2.const_mul (1/2:ℝ)).congr
    filter_upwards [ae_height_pos] with w hw
    exact (integral_norm_X φ ψ p w.2 hw).symm

/-- Pull the two scalar factors through the original geometric integrations. -/
lemma value_integrand (φ ψ : ℝ → ℂ) (p X : ℝ) :
    (Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.value φ ψ X/(X:ℂ)=
      ∫y : ℝ in Ioi 0,∫v : ℝ,(Real.exp (-p*X^2):ℂ)*
        CommonSeedUniversalKernel.integrand φ ψ X y v/(X:ℂ) := by
  unfold CommonSeedUniversalKernel.value
  simp only [integral_div,integral_const_mul]

/-- The Gaussian-weighted original kernel is absolutely integrable on the positive axis. -/
theorem integrable_gaussian (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    IntegrableOn (fun X : ℝ => (Real.exp (-p*X^2):ℂ)*
      CommonSeedUniversalKernel.value φ ψ X/(X:ℂ)) (Ioi 0) := by
  have ho := integrable_original φ ψ hφ hψ ha hc hp hφs hψs
  apply ho.integral_prod_left.congr
  filter_upwards [ho.prod_right_ae] with X hX
  rw [value_integrand]
  exact integral_prod _ hX

/-- The evaluated horizontal Gaussian, with all original geometric normalizations visible. -/
def heightKernel (φ ψ : ℝ → ℂ) (p y z : ℝ) : ℂ :=
  (φ y*conj (ψ z)/(y:ℂ)^2)*(Real.exp (-p*y*z):ℂ)*
    ((Real.sqrt (Real.pi/(p*z/y))*Real.exp (-(2*Real.pi*(1+z/y))^2/(4*(p*z/y))):ℝ):ℂ)/(z:ℂ)

/-- The Gaussian transform of the literal original universal kernel, by justified square
substitution and Gaussian horizontal integration. No singular threshold kernel is used. -/
theorem gaussian_transform (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    (∫X : ℝ in Ioi 0,(Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.value φ ψ X/(X:ℂ))=
      (1/2:ℂ)*∫z : ℝ in Ioi 0,∫y : ℝ in Ioi 0,heightKernel φ ψ p y z := by
  have ho := integrable_original φ ψ hφ hψ ha hc hp hφs hψs
  have hs := integrable_squared φ ψ hφ hψ ha hc hp hφs hψs
  have hswap := integral_integral_swap (f := fun (X : ℝ) (w : ℝ×ℝ) =>
    (Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.integrand φ ψ X w.1 w.2/(X:ℂ)) ho
  have hsswap := integral_integral_swap (f := fun (z : ℝ) (w : ℝ×ℝ) =>
    squared φ ψ p w.1 w.2 z/(z:ℂ)) hs
  calc
    _=∫X : ℝ in Ioi 0,∫w : ℝ×ℝ,(Real.exp (-p*X^2):ℂ)*
        CommonSeedUniversalKernel.integrand φ ψ X w.1 w.2/(X:ℂ) ∂geometricMeasure := by
      apply integral_congr_ae
      filter_upwards [ho.prod_right_ae] with X hX
      rw [value_integrand]
      exact (integral_prod _ hX).symm
    _=∫w : ℝ×ℝ,(∫X : ℝ in Ioi 0,(Real.exp (-p*X^2):ℂ)*
        CommonSeedUniversalKernel.integrand φ ψ X w.1 w.2/(X:ℂ)) ∂geometricMeasure := hswap
    _=(1/2:ℂ)*∫w : ℝ×ℝ,(∫z : ℝ in Ioi 0,squared φ ψ p w.1 w.2 z/(z:ℂ)) ∂geometricMeasure := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_height_pos] with w hw
      exact integral_X φ ψ p w.2 hw
    _=(1/2:ℂ)*∫z : ℝ in Ioi 0,∫w : ℝ×ℝ,squared φ ψ p w.1 w.2 z/(z:ℂ) ∂geometricMeasure := by
      rw [hsswap]
    _=_ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hs.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with z hz hi
      change (∫w : ℝ×ℝ,squared φ ψ p w.1 w.2 z/(z:ℂ)
        ∂(volume.restrict (Ioi 0)).prod volume)=_
      rw [integral_prod _ hz]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [integral_div,integral_v φ ψ hp hy hi]
      rfl

end DirichletWeylBound.CommonSeedGaussianFubini
