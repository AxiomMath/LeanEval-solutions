module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripFourierDecay

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ExponentialFourierMoment
open Complex MeasureTheory Set Filter StripFourierDecay
open scoped Topology FourierTransform

lemma integrable_exp_abs {a : ℝ} (ha : 0<a) : Integrable (fun v : ℝ => Real.exp (-a*|v|)) := by
  have hp : IntegrableOn (fun v : ℝ => Real.exp (-a*|v|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
      (fun v hv => by rw [abs_of_pos hv]) measurableSet_Ioi
  have hn : IntegrableOn (fun v : ℝ => Real.exp (-a*|v|)) (Iic 0) := by
    simpa only [neg_zero,abs_neg] using IntegrableOn.comp_neg_Iic (μ:=volume) (c:=(0:ℝ))
      (f:=fun v : ℝ => Real.exp (-a*|v|)) (by simpa only [neg_zero] using hp)
  simpa only [Iic_union_Ici,integrableOn_univ] using hn.union hp

lemma weighted_integrable {g : ℝ→ℂ} (hg : Continuous g) {a d C : ℝ} (hd : d<a)
    (hb : ∀v : ℝ,‖g v‖≤C*Real.exp (-a*|v|)) :
    Integrable (fun v : ℝ => Real.exp (d*|v|)*‖g v‖) := by
  apply ((integrable_exp_abs (sub_pos.mpr hd)).const_mul C).mono' (by fun_prop)
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (d*|v|)*(C*Real.exp (-a*|v|)) :=
      mul_le_mul_of_nonneg_left (hb v) (Real.exp_pos _).le
    _ = C*Real.exp (-(a-d)*|v|) := by rw [mul_left_comm,←Real.exp_add];congr 2;ring

lemma inverse_continuous {f : ℂ→ℂ} {β A b : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|≤β) :
    Continuous (𝓕⁻ (slice f b)) := by
  have hc : Continuous (𝓕 (slice f b)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_slice hf hbound hb)
  convert hc.comp continuous_neg using 1
  funext v
  exact Real.fourierInv_eq_fourier_neg _ _

lemma integrable_exp_inverse {f : ℂ→ℂ} {β A b : ℝ} (hβ : 0<β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|<β) :
    Integrable (fun v : ℝ => (Real.exp (2*Real.pi*b*v):ℂ)*(𝓕⁻ (slice f 0)) v) := by
  obtain ⟨C,hC,hbC⟩ := decay hβ.le hf hbound
  have hi := weighted_integrable (inverse_continuous hf hbound (b:=0) (by simpa using hβ.le))
    (show 2*Real.pi*|b|<2*Real.pi*β by nlinarith [Real.pi_pos]) (by simpa only [neg_mul] using hbC)
  apply hi.mono' (by
    have hc := inverse_continuous hf hbound (b:=0) (by simpa using hβ.le)
    fun_prop)
  filter_upwards [] with v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hh := le_abs_self (b*v)
  rw [abs_mul] at hh
  nlinarith [Real.pi_pos]

/-- True complex Fourier evaluation follows from inversion of an absolutely integrable shifted line. -/
theorem integral_exp_inverse {f : ℂ→ℂ} {β A b : ℝ} (hβ : 0<β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|<β) :
    (∫v : ℝ,(Real.exp (2*Real.pi*b*v):ℂ)*(𝓕⁻ (slice f 0)) v)=f ((b:ℂ)*I) := by
  have hi : Integrable (𝓕⁻ (slice f b)) := by
    convert integrable_exp_inverse hβ hf hbound hb using 1
    funext v
    exact inverse_shift hβ.le hf hbound hb.le v
  have hif : Integrable (𝓕 (slice f b)) := by
    convert hi.comp_neg using 1
    funext v
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  have h := (integrable_slice hf hbound hb.le).fourier_fourierInv_eq hif
    (continuous_slice hf hb.le).continuousAt (v:=0)
  rw [Real.fourier_eq'] at h
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
  simp_rw [inverse_shift hβ.le hf hbound hb.le] at h
  simpa [slice] using h

end DirichletWeylBound.ExponentialFourierMoment
