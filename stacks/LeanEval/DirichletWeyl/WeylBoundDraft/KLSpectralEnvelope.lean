module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLSpectralEnvelope
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

/-- This kernel envelope retains the essential exponential order decay. -/
def envelope (t : ℝ) : ℝ := (1+|t|)*Real.exp (-Real.pi*|t|/2)
def dual (t : ℝ) : ℝ := Real.exp (-Real.pi*|t|/2)/(1+|t|)^2
def spatialFactor (x : Positive) : ℝ :=
  (Real.exp 1*Real.sqrt Real.pi)*(x:ℝ)^(-(1/2:ℝ))

lemma continuous_envelope : Continuous envelope := by unfold envelope;fun_prop
lemma continuous_dual : Continuous dual := by
  unfold dual
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-Real.pi*|t|/2))).div
    (by fun_prop) (fun t => pow_ne_zero _ (by positivity))
lemma continuous_spatialFactor : Continuous spatialFactor := by
  unfold spatialFactor
  apply Continuous.const_mul
  exact continuous_subtype_val.rpow_const (fun x => Or.inl x.property.ne')
lemma envelope_nonneg (t : ℝ) : 0≤envelope t := by unfold envelope;positivity
lemma spatialFactor_nonneg (x : Positive) : 0≤spatialFactor x := by
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    (Real.rpow_nonneg x.property.le _)

lemma kernel_bound (t : ℝ) (x : Positive) :
    ‖BesselK.K (I*t) x‖≤envelope t*spatialFactor x := by
  have hpow : (1+|t|)^(1/2:ℝ)≤1+|t| := by
    calc
      _ ≤ (1+|t|)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
      _ = _ := Real.rpow_one _
  apply (BesselKOrderDecay.norm_K_imaginary_le t x.property).trans
  calc
    _ ≤ (Real.exp 1*Real.sqrt Real.pi)*(x:ℝ)^(-(1/2:ℝ))*(1+|t|)*Real.exp (-Real.pi*|t|/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (spatialFactor_nonneg x)) (Real.exp_pos _).le
    _ = _ := by unfold envelope spatialFactor;ring

lemma exp_sinh_le_one (t : ℝ) : Real.exp (-Real.pi*t)*Real.sinh (Real.pi*t)≤1 := by
  have hs : Real.sinh (Real.pi*t)≤Real.exp (Real.pi*t) := by
    rw [←Real.cosh_add_sinh]
    linarith [Real.cosh_pos (Real.pi*t)]
  calc
    _ ≤ Real.exp (-Real.pi*t)*Real.exp (Real.pi*t) := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add];simp

lemma dual_density {t : ℝ} (ht : 0<t) :
    spectralWeight t*‖dual t‖^2≤(2/Real.pi^2)/(1+t)^2 := by
  have hsq : (Real.exp (-Real.pi*t/2))^2=Real.exp (-Real.pi*t) := by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  have hb : t/(1+t)^4≤1/(1+t)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg t]
  have hs : 0≤Real.sinh (Real.pi*t) := Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le ht.le)
  rw [dual,Real.norm_eq_abs,sq_abs,div_pow,abs_of_pos ht,hsq]
  calc
    _ = (2/Real.pi^2)*(t/(1+t)^4)*(Real.exp (-Real.pi*t)*Real.sinh (Real.pi*t)) := by
      unfold spectralWeight
      ring
    _ ≤ (2/Real.pi^2)*(t/(1+t)^4)*1 := mul_le_mul_of_nonneg_left (exp_sinh_le_one t) (by positivity)
    _ ≤ (2/Real.pi^2)*(1/(1+t)^2) := by rw [mul_one];exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

lemma memLp_dual : MemLp (fun t : Positive => dual t) 2 spectral := by
  have hm : AEStronglyMeasurable (fun t : Positive => dual t) spectral :=
    (continuous_dual.comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t : ℝ => ‖dual t‖^2)]
  have hi : Integrable (fun t : ℝ => (1+|t|)^(-2:ℝ)) := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)
  apply (hi.integrableOn.const_mul (2/Real.pi^2)).mono'
    ((((by unfold spectralWeight;fun_prop : Continuous spectralWeight)).mul (continuous_dual.norm.pow 2)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  change ‖spectralWeight t*‖dual t‖^2‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_pos ⟨t,ht⟩).le (sq_nonneg _)),abs_of_pos ht]
  rw [show (-2:ℝ)=-(2:ℝ) by norm_num,Real.rpow_neg (by linarith : 0≤1+t),Real.rpow_two]
  exact (dual_density ht).trans_eq (by ring)

end DirichletWeylBound.KLSpectralEnvelope
