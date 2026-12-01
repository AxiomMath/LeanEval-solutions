module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFrequencySeedIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianExponentialBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactGaussianConstantMoment
open Complex MeasureTheory CompactSmoothL2Tests

lemma integrable_product {ε : ℝ} (hε : 0<ε) (a : space) :
    Integrable (fun p : ℝ×ℝ=>a.val p.1*Complex.exp
      (-(ε:ℂ)*(p.2:ℂ)^2+(Complex.I*p.1-1/2)*p.2)) := by
  have ha : Integrable (fun v : ℝ=>‖a.val v‖) :=
    ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm
  have hg := GaussianExponentialBound.integrable_weight hε (1/2) 0
  have hc : Continuous (fun p : ℝ×ℝ=>a.val p.1*Complex.exp
      (-(ε:ℂ)*(p.2:ℂ)^2+(Complex.I*p.1-1/2)*p.2)) := by
    have := (smooth a).continuous
    fun_prop
  apply (ha.mul_prod hg).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [pow_zero,one_mul,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he : (-(ε:ℂ)*(p.2:ℂ)^2+(Complex.I*p.1-1/2)*p.2).re= -ε*p.2^2-p.2/2 := by
    simp [Complex.mul_re,Complex.mul_im,pow_two]
    ring
  rw [he]
  linarith [neg_le_abs p.2]

lemma integral_plane_wave {ε : ℝ} (hε : 0<ε) (v : ℝ) :
    (∫r : ℝ,Complex.exp (-(ε:ℂ)*(r:ℂ)^2+(Complex.I*v-1/2)*r))=
      (Real.sqrt (Real.pi/ε):ℂ)*GaussianMellinKernel.kernel ε v 1 := by
  have hb : (-(ε:ℂ)).re<0 := by simpa using neg_neg_of_pos hε
  have H := integral_cexp_quadratic hb (Complex.I*v-1/2) 0
  simp only [add_zero] at H
  rw [H]
  have hs : ((Real.pi:ℂ)/(-(-(ε:ℂ))))^(1/2:ℂ)=(Real.sqrt (Real.pi/ε):ℂ) := by
    rw [neg_neg,←Complex.ofReal_div,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0≤Real.pi/ε)]
    norm_num
  rw [hs,GaussianMellinKernel.kernel]
  congr 1
  congr 1
  push_cast
  field_simp
  ring

/-- The true constant pairing of a Gaussian-smoothed compact-frequency seed is its Mellin value at the pole. -/
lemma integral_smooth {ε : ℝ} (hε : 0<ε) (a : space) :
    (∫r : ℝ,SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a) r*
      (Real.exp (-r/2):ℂ))=CompactGaussianMellin.value ε a 1 := by
  calc
    _=(2*Real.pi:ℂ)⁻¹*∫r : ℝ,∫v : ℝ,a.val v*Complex.exp
        (-(ε:ℂ)*(r:ℂ)^2+(Complex.I*v-1/2)*r) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with r
      rw [SchwartzGaussianMultiplier.smooth_apply,CompactFrequencySeedIntegral.seed_eq]
      simp only [←integral_const_mul,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with v
      rw [Complex.ofReal_exp,Complex.ofReal_exp]
      have he : (↑(-ε*r^2):ℂ)+Complex.I*v*r+↑(-r/2)=
          -(ε:ℂ)*(r:ℂ)^2+(Complex.I*v-1/2)*r := by push_cast;ring
      rw [←he,Complex.exp_add,Complex.exp_add]
      ring
    _=(2*Real.pi:ℂ)⁻¹*∫v : ℝ,∫r : ℝ,a.val v*Complex.exp
        (-(ε:ℂ)*(r:ℂ)^2+(Complex.I*v-1/2)*r) := by
      exact congrArg (fun w : ℂ=>(2*Real.pi:ℂ)⁻¹*w)
        (integral_integral_swap (integrable_product hε a)).symm
    _=CompactGaussianMellin.value ε a 1 := by
      simp_rw [integral_const_mul,integral_plane_wave hε]
      rw [CompactGaussianMellin.value,GaussianMellinKernel.normal,Complex.ofReal_div,
        Complex.ofReal_mul,Complex.ofReal_ofNat]
      rw [←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      ring

end DirichletWeylBound.CompactGaussianConstantMoment
