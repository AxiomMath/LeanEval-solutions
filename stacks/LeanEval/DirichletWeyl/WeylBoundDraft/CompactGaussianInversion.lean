module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFrequencySeedIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactGaussianInversion
open Complex Set MeasureTheory CompactSmoothL2Tests GaussianMellinKernel

lemma integrable_product {ε : ℝ} (hε : 0<ε) (a : space) (σ u : ℝ) :
    Integrable (fun p : ℝ × ℝ=>a.val p.1*kernel ε p.1 ((σ:ℂ)+(p.2:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(p.2:ℂ)*Complex.I)*u)) := by
  obtain ⟨R,hR⟩ := (compact a).exists_bound_of_continuousOn continuous_id.continuousOn
  let R' := max R 0
  let D := Real.exp ((|σ-1/2|^2+R'^2)/(4*ε))
  have ha : Integrable (fun v : ℝ=>‖a.val v‖) :=
    ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm
  have hg : Integrable (fun t : ℝ=>Real.exp (-t^2/(8*ε))) := by
    convert integrable_exp_neg_mul_sq (by positivity : 0<1/(8*ε)) using 1
    ext t
    congr 1
    ring
  have hca := (smooth a).continuous
  have hc : Continuous (fun p : ℝ × ℝ=>a.val p.1*kernel ε p.1 ((σ:ℂ)+(p.2:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(p.2:ℂ)*Complex.I)*u)) := by
    unfold kernel
    fun_prop
  apply ((ha.mul_const (D*Real.exp (σ*u))).mul_prod hg).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_mul,norm_mul,Complex.norm_exp]
  have hr : (((σ:ℂ)+(p.2:ℂ)*Complex.I)*u).re=σ*u := by simp
  rw [hr]
  by_cases hv : p.1∈tsupport a.val
  · have hvR : |p.1|≤R' := (hR p.1 hv).trans (le_max_left _ _)
    have hb := GaussianMellinKernel.strip_bound hε (le_max_right R 0) (abs_nonneg (σ-1/2)) hvR
      (s:=(σ:ℂ)+(p.2:ℂ)*Complex.I) (by simp)
    simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (Real.exp_pos _).le).trans_eq (by ring)
  · rw [image_eq_zero_of_notMem_tsupport hv,norm_zero,zero_mul,zero_mul,zero_mul,zero_mul]

/-- Exact vertical inversion of the genuine compact-frequency Gaussian convolution. -/
lemma integral_value {ε : ℝ} (hε : 0<ε) (a : space) (σ u : ℝ) :
    (∫t : ℝ,CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u))=
      (Real.exp (u/2-ε*u^2):ℂ)*(∫v : ℝ,a.val v*Complex.exp (Complex.I*v*u)) := by
  calc
    _=(normal ε:ℂ)*∫t : ℝ,∫v : ℝ,a.val v*kernel ε v ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u) := by
      unfold CompactGaussianMellin.value
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [integral_mul_const]
      ring
    _=(normal ε:ℂ)*∫v : ℝ,∫t : ℝ,a.val v*kernel ε v ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u) := by
      exact congrArg (fun x : ℂ => (normal ε:ℂ)*x)
        (integral_integral_swap (integrable_product hε a σ u)).symm
    _=∫v : ℝ,a.val v*Complex.exp ((u/2-ε*u^2:ℝ)+Complex.I*v*u) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      rw [←mul_assoc,mul_comm (normal ε:ℂ) (a.val v),mul_assoc,
        GaussianMellinInversion.normalized_integral hε]
      simp only [mul_assoc]
    _=_ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      rw [Complex.exp_add,←Complex.ofReal_exp]
      ring

lemma normalized_integral {ε : ℝ} (hε : 0<ε) (a : space) (σ u : ℝ) :
    (2*Real.pi:ℂ)⁻¹*(∫t : ℝ,CompactGaussianMellin.value ε a ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u))=
      (Real.exp (u/2):ℂ)*SchwartzGaussianMultiplier.smooth ε hε (AllCuspCompactFrequency.seed a) u := by
  rw [integral_value hε,SchwartzGaussianMultiplier.smooth_apply,CompactFrequencySeedIntegral.seed_eq,
    show u/2-ε*u^2=u/2+(-ε*u^2) by ring,Real.exp_add,Complex.ofReal_mul]
  ring

end DirichletWeylBound.CompactGaussianInversion
