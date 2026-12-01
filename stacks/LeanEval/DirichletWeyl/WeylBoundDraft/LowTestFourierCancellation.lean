module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestWeightedStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialFourierMoment

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestFourierCancellation
open Complex MeasureTheory Set StripFourierDecay LowTestSchwartzPacket
open scoped FourierTransform SchwartzMap

def inverse (T : ℝ) (hT : 0<T) : 𝓢(ℝ,ℂ) := 𝓕⁻ (weightedProfile T hT)

lemma slice_zero (T : ℝ) (hT : 0<T) : slice (weighted T) 0=(weightedProfile T hT : ℝ→ℂ) := by
  funext t
  simp only [slice,ofReal_zero,zero_mul,add_zero]
  rfl

lemma inverse_coe (T : ℝ) (hT : 0<T) :
    (𝓕⁻ (slice (weighted T) 0))=(inverse T hT : ℝ→ℂ) := by
  rw [slice_zero T hT,←SchwartzMap.fourierInv_coe]
  rfl

lemma differentiable_strip (T : ℝ) :
    DifferentiableOn ℂ (weighted T) {z : ℂ | |z.im|≤(11:ℝ)/8} := by
  intro z hz
  exact (LowTestWeightedStrip.analytic T (by change |z.im|≤11/8 at hz;linarith)).differentiableAt.differentiableWithinAt

theorem decay (T : ℝ) (hT : 0<T) : ∃C : ℝ,0≤C ∧ ∀v : ℝ,
    ‖inverse T hT v‖≤C*Real.exp (-2*Real.pi*(11/8)*|v|) := by
  obtain ⟨A,hA,hb⟩ := LowTestWeightedStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2)
  simpa only [inverse_coe T hT] using StripFourierDecay.decay (by norm_num : (0:ℝ)≤11/8) (differentiable_strip T) hb

lemma integrable_exp (T : ℝ) (hT : 0<T) {b : ℝ} (hb : |b|<11/8) :
    Integrable (fun v : ℝ => (Real.exp (2*Real.pi*b*v):ℂ)*inverse T hT v) := by
  obtain ⟨A,hA,hbA⟩ := LowTestWeightedStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2)
  simpa only [inverse_coe T hT] using ExponentialFourierMoment.integrable_exp_inverse
    (by norm_num : (0:ℝ)<11/8) (differentiable_strip T) hbA hb

lemma integral_exp (T : ℝ) (hT : 0<T) {b : ℝ} (hb : |b|<11/8) :
    (∫v : ℝ,(Real.exp (2*Real.pi*b*v):ℂ)*inverse T hT v)=weighted T ((b:ℂ)*I) := by
  obtain ⟨A,hA,hbA⟩ := LowTestWeightedStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2)
  simpa only [inverse_coe T hT] using ExponentialFourierMoment.integral_exp_inverse
    (by norm_num : (0:ℝ)<11/8) (differentiable_strip T) hbA hb

lemma integral_zero (T : ℝ) (hT : 0<T) : (∫v : ℝ,inverse T hT v)=0 := by
  simpa [weighted_zero] using integral_exp T hT (b:=0) (by norm_num)

lemma cosh_decomposition (T : ℝ) (hT : 0<T) (v : ℝ) :
    (Real.cosh (2*Real.pi*v):ℂ)*inverse T hT v=
      ((Real.exp (2*Real.pi*1*v):ℂ)*inverse T hT v+
        (Real.exp (2*Real.pi*(-1)*v):ℂ)*inverse T hT v)/2 := by
  rw [Real.cosh_eq]
  rw [show 2*Real.pi*(-1)*v=-(2*Real.pi*v) by ring]
  push_cast
  simp only [mul_one]
  ring

lemma integrable_cosh (T : ℝ) (hT : 0<T) :
    Integrable (fun v : ℝ => (Real.cosh (2*Real.pi*v):ℂ)*inverse T hT v) := by
  simp_rw [cosh_decomposition]
  exact ((integrable_exp T hT (b:=1) (by norm_num)).add (integrable_exp T hT (b:= -1) (by norm_num))).div_const 2

/-- The actual zeros W(i)=W(-i)=0 give the extra absolutely convergent cosh cancellation. -/
theorem integral_cosh_zero (T : ℝ) (hT : 0<T) :
    (∫v : ℝ,(Real.cosh (2*Real.pi*v):ℂ)*inverse T hT v)=0 := by
  simp_rw [cosh_decomposition]
  rw [integral_div,integral_add (integrable_exp T hT (b:=1) (by norm_num))
    (integrable_exp T hT (b:= -1) (by norm_num)),integral_exp T hT (by norm_num),integral_exp T hT (by norm_num)]
  simp [LowTestWeightedStrip.weighted_I,LowTestWeightedStrip.weighted_neg_I]

lemma cosh_le_exp (v : ℝ) : Real.cosh v≤Real.exp |v| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self v)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs v)
  linarith

lemma integrable_power (T : ℝ) (hT : 0<T) :
    Integrable (fun v : ℝ => (Real.cosh (2*Real.pi*v))^(5/4:ℝ)*‖inverse T hT v‖) := by
  obtain ⟨C,hC,hb⟩ := decay T hT
  have hi := ExponentialFourierMoment.weighted_integrable (inverse T hT).continuous
    (show 2*Real.pi*(5/4:ℝ)<2*Real.pi*(11/8) by nlinarith [Real.pi_pos]) (by simpa only [neg_mul] using hb)
  apply hi.mono' (by
    have hc : Continuous (fun v : ℝ => (Real.cosh (2*Real.pi*v))^(5/4:ℝ)) := by fun_prop (disch := positivity)
    exact (hc.mul (inverse T hT).continuous.norm).aestronglyMeasurable)
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (Real.exp |2*Real.pi*v|)^(5/4:ℝ) := Real.rpow_le_rpow (Real.cosh_pos _).le (cosh_le_exp _) (by norm_num)
    _ = _ := by rw [←Real.exp_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos];congr 1;ring

end DirichletWeylBound.LowTestFourierCancellation
