module
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.KLLaplacePackets
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

@[expose] def packet (a t : ℝ) : ℂ := (Real.pi*(Real.cos (a*t)-1)/(t*Real.sinh (Real.pi*t)):ℝ)
@[expose] def value (a x : ℝ) : ℂ := (Real.exp (-Real.cosh a*x)-Real.exp (-x):ℝ)

lemma continuous_packet (a : ℝ) : Continuous (fun t : Positive => packet a t) := by
  unfold packet
  apply Complex.continuous_ofReal.comp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact mul_ne_zero t.property.ne' (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property)).ne'

lemma continuous_value (a : ℝ) : Continuous (value a) := by unfold value;fun_prop

lemma packet_weight (a : ℝ) {t : ℝ} (ht : 0<t) :
    (spectralWeight t:ℂ)*packet a t=(2/(Real.pi:ℂ))*(Real.cos (a*t)-1:ℝ) := by
  have hs : Real.sinh (Real.pi*t)≠0 := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne'
  unfold packet
  norm_cast
  unfold spectralWeight
  field_simp [ht.ne',hs,Real.pi_ne_zero]

lemma packet_density (a : ℝ) {t : ℝ} (ht : 0<t) :
    spectralWeight t*‖packet a t‖^2=2*(Real.cos (a*t)-1)^2/(t*Real.sinh (Real.pi*t)) := by
  have hs : Real.sinh (Real.pi*t)≠0 := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne'
  unfold packet spectralWeight
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  field_simp [ht.ne',hs,Real.pi_ne_zero]

lemma cosine_ratio (a : ℝ) {t : ℝ} (ht : 0<t) :
    |Real.cos (a*t)-1|/t≤(|a|+2)/(1+t) := by
  have h1 : |Real.cos (a*t)-1|≤|a| *t := by
    simpa only [Real.cos_zero,sub_zero,abs_mul,abs_of_pos ht] using Real.abs_cos_sub_cos_le (a*t) 0
  have h2 : |Real.cos (a*t)-1|≤2 := by
    have h := abs_sub (Real.cos (a*t)) 1
    have hc := Real.abs_cos_le_one (a*t)
    norm_num at h
    linarith
  rw [div_le_div_iff₀ ht (by positivity)]
  nlinarith

/-- The explicit packet has an integrable rational majorant in the exact spectral measure. -/
lemma packet_density_le (a : ℝ) {t : ℝ} (ht : 0<t) :
    spectralWeight t*‖packet a t‖^2≤((2/Real.pi)*(|a|+2)^2)/(1+t)^2 := by
  have hs : 0<Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hd : Real.pi*t^2≤t*Real.sinh (Real.pi*t) := by
    have h := Real.self_le_sinh_iff.mpr (mul_pos Real.pi_pos ht).le
    nlinarith
  rw [packet_density a ht]
  calc
    _ ≤ 2*(Real.cos (a*t)-1)^2/(Real.pi*t^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = (2/Real.pi)*(|Real.cos (a*t)-1|/t)^2 := by rw [div_pow,sq_abs];ring
    _ ≤ (2/Real.pi)*((|a|+2)/(1+t))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (cosine_ratio a ht) 2) (by positivity)
    _ = _ := by rw [div_pow];ring

lemma memLp_packet (a : ℝ) : MemLp (fun t : Positive => packet a t) 2 spectral := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_packet a).aestronglyMeasurable).mpr
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t : ℝ => ‖packet a t‖^2)]
  have hi : Integrable (fun t : ℝ => (1+|t|)^(-2:ℝ)) := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)
  have hm : AEStronglyMeasurable (fun t : ℝ => spectralWeight t • ‖packet a t‖^2) (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold spectralWeight packet
    fun_prop (disch := aesop)
  apply (hi.integrableOn.const_mul ((2/Real.pi)*(|a|+2)^2)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  rw [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (spectralWeight_pos ⟨t,ht⟩).le (sq_nonneg _)),abs_of_pos ht]
  rw [show (-2:ℝ)=-(2:ℝ) by norm_num,Real.rpow_neg (by linarith : 0≤1+t),Real.rpow_two]
  exact (packet_density_le a ht).trans_eq (by ring)

@[expose] def spectralVector (a : ℝ) : Hspec := (memLp_packet a).toLp (fun t : Positive => packet a t)
lemma spectralVector_ae (a : ℝ) : (spectralVector a : Positive→ℂ)=ᵐ[spectral] (fun t => packet a t) :=
  (memLp_packet a).coeFn_toLp

/-- Cancellation at x=0 makes the Laplace difference genuinely spatial L2. -/
lemma norm_value_le (a : ℝ) {x : ℝ} (hx : 0<x) :
    ‖value a x‖≤(Real.cosh a-1)*x*Real.exp (-x) := by
  have hc : 0≤Real.cosh a-1 := sub_nonneg.mpr (Real.one_le_cosh a)
  have he : Real.exp (-Real.cosh a*x)≤Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
  have hp : Real.exp (-Real.cosh a*x)=Real.exp (-x)*Real.exp (-((Real.cosh a-1)*x)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [value,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr he),hp]
  have h := Real.add_one_le_exp (-((Real.cosh a-1)*x))
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le]

lemma value_density_le (a : ℝ) {x : ℝ} (hx : 0<x) :
    spatialWeight x*‖value a x‖^2≤(Real.cosh a-1)^2*(x*Real.exp (-2*x)) := by
  have hc : 0≤Real.cosh a-1 := sub_nonneg.mpr (Real.one_le_cosh a)
  have he : (Real.exp (-x))^2=Real.exp (-2*x) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (1/x)*((Real.cosh a-1)*x*Real.exp (-x))^2 := by
      unfold spatialWeight
      gcongr
      exact norm_value_le a hx
    _ = _ := by rw [mul_pow,mul_pow,he];field_simp

lemma memLp_value (a : ℝ) : MemLp (fun x : Positive => value a x) 2 spatial := by
  apply (memLp_two_iff_integrable_sq_norm ((continuous_value a).comp continuous_subtype_val).aestronglyMeasurable).mpr
  change Integrable (fun x : Positive => ‖value a x‖^2) spatial
  rw [integrable_spatial (fun x : ℝ => ‖value a x‖^2)]
  have hi : IntegrableOn (fun x : ℝ => x*Real.exp (-2*x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=1) (p:=1) (by norm_num) (by norm_num) (by norm_num : (0:ℝ)<2)
  have hm : AEStronglyMeasurable (fun x : ℝ => spatialWeight x • ‖value a x‖^2) (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    change ContinuousOn (fun x : ℝ => (1/x)*‖value a x‖^2) (Ioi 0)
    exact (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)).mul
      ((continuous_value a).norm.continuousOn.pow 2)
  apply (hi.const_mul ((Real.cosh a-1)^2)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (spatialWeight_pos ⟨x,hx⟩).le (sq_nonneg _))]
  exact value_density_le a hx

@[expose] def spatialVector (a : ℝ) : Hspace := (memLp_value a).toLp (fun x : Positive => value a x)
lemma spatialVector_ae (a : ℝ) : (spatialVector a : Positive→ℂ)=ᵐ[spatial] (fun x => value a x) :=
  (memLp_value a).coeFn_toLp

end DirichletWeylBound.KLLaplacePackets
