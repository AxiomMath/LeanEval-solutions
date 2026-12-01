module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusGaussianCoordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedMinusGaussianIntegrability
open Complex MeasureTheory Set CommonSeedMinusGaussianCoordinates
open scoped ComplexConjugate

lemma integrable_norm_div_pow (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) (n : ℕ) : Integrable (fun y : ℝ => ‖φ y‖/y^n) := by
  let f : ℝ → ℝ := fun y => ‖φ y‖/(max a y)^n
  have hc : Continuous f := hφ.norm.div (by fun_prop)
    (fun y => pow_ne_zero n (ne_of_gt (ha.trans_le (le_max_left a y))))
  have hk : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro y hy
    exact hs (fun hz => hy (by simp [f,hz]))
  have he : f=(fun y : ℝ => ‖φ y‖/y^n) := by
    funext y
    by_cases hy : a≤y
    · simp [f,max_eq_right hy]
    · have hz : φ y=0 := by by_contra hn; exact hy (hs hn).1
      simp [f,hz]
  rw [←he]
  exact hc.integrable_of_hasCompactSupport hk

lemma norm_squared (φ ψ : ℝ → ℂ) (p v : ℝ) {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    ‖squared φ ψ p y v z/(z:ℂ)‖=
      (‖φ y‖/y^2)*(‖ψ z‖/z)*Real.exp (-p*z*(v^2+y^2)/y) := by
  have he : ‖Complex.exp (2*Real.pi*I*((v-z*v/y:ℝ):ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp
  simp only [squared,norm_div,norm_mul,norm_conj,norm_pow,he,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hy,abs_of_pos hz,abs_of_pos (Real.exp_pos _),mul_one]
  ring

lemma gaussian_majorant (φ ψ : ℝ → ℂ) {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφ : Function.support φ⊆Icc a b) (hψ : Function.support ψ⊆Icc c d) (y v z : ℝ) :
    ‖squared φ ψ p y v z/(z:ℂ)‖≤
      (‖ψ z‖/z)*((‖φ y‖/y^2)*Real.exp (-(p*c/(max a b))*v^2)) := by
  by_cases hφ0 : φ y=0
  · simp [squared,hφ0]
  by_cases hψ0 : ψ z=0
  · simp [squared,hψ0]
  have hys := hφ hφ0
  have hzs := hψ hψ0
  have hy := ha.trans_le hys.1
  have hz := hc.trans_le hzs.1
  have hB := ha.trans_le (le_max_left a b)
  have hr : p*c/(max a b)≤p*z/y := by
    calc
      _≤p*c/y := div_le_div_of_nonneg_left (mul_pos hp hc).le hy (hys.2.trans (le_max_right a b))
      _≤_ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzs.1 hp.le) hy.le
  have he : -p*z*(v^2+y^2)/y≤-(p*c/(max a b))*v^2 := by
    have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg v)
    have hid : -p*z*(v^2+y^2)/y=-(p*z/y)*v^2-p*z*y := by field_simp; ring
    rw [hid]
    nlinarith [mul_pos (mul_pos hp hz) hy]
  rw [norm_squared φ ψ p v hy hz]
  have key := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (mul_nonneg (div_nonneg (norm_nonneg (φ y)) (sq_nonneg y))
      (div_nonneg (norm_nonneg (ψ z)) hz.le))
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> ring

/-- Absolute integrability of the actual square-substituted three-variable kernel. -/
theorem integrable_squared (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    Integrable (fun w : ℝ×(ℝ×ℝ) => squared φ ψ p w.2.1 w.2.2 w.1/(w.1:ℂ))
      (volume.prod (volume.prod volume)) := by
  have h1 := integrable_norm_div_pow φ hφ ha hφs 2
  have h2 : Integrable (fun z : ℝ => ‖ψ z‖/z) := by
    simpa using integrable_norm_div_pow ψ hψ hc hψs 1
  have hg := integrable_exp_neg_mul_sq (show 0<p*c/(max a b) by positivity)
  apply (h2.mul_prod (h1.mul_prod hg)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold squared
    fun_prop
  · exact ae_of_all _ (fun w => gaussian_majorant φ ψ ha hc hp hφs hψs w.2.1 w.2.2 w.1)

end DirichletWeylBound.CommonSeedMinusGaussianIntegrability
