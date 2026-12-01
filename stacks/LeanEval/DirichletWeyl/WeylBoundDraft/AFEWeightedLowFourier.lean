module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowWideStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowFourier
open Complex MeasureTheory Set StripFourierDecay AFEWeightedLowSchwartz AFEWeightedLowWideStrip
open scoped FourierTransform SchwartzMap

def inverse {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : 𝓢(ℝ,ℂ) := 𝓕⁻ (profile T hT χ j hj x hx)

lemma slice_zero {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : slice (weighted T χ j x) 0=(profile T hT χ j hj x hx : ℝ→ℂ) := by
  funext t
  simp only [slice,ofReal_zero,zero_mul,add_zero]
  rfl

lemma inverse_coe {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    (𝓕⁻ (slice (weighted T χ j x) 0))=(inverse T hT χ j hj x hx : ℝ→ℂ) := by
  rw [slice_zero T hT χ j hj x hx,←SchwartzMap.fourierInv_coe]
  rfl

lemma differentiable_strip {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    DifferentiableOn ℂ (weighted T χ j x) {z : ℂ | |z.im|≤(11:ℝ)/8} := by
  intro z hz
  exact (AFEWeightedLowWideStrip.analytic T χ j hj hx (by change |z.im|≤11/8 at hz;linarith)).differentiableAt.differentiableWithinAt

theorem decay {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : ∃C : ℝ,0≤C ∧ ∀v : ℝ,
    ‖inverse T hT χ j hj x hx v‖≤C*Real.exp (-2*Real.pi*(11/8)*|v|) := by
  obtain ⟨A,hA,hb⟩ := AFEWeightedLowWideStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2) χ j hj hx
  simpa only [inverse_coe T hT χ j hj x hx] using StripFourierDecay.decay (by norm_num : (0:ℝ)≤11/8) (differentiable_strip T χ j hj x hx) hb

lemma integrable_exp {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {b : ℝ} (hb : |b|<11/8) :
    Integrable (fun v : ℝ => (Real.exp (2*Real.pi*b*v):ℂ)*inverse T hT χ j hj x hx v) := by
  obtain ⟨A,hA,hbA⟩ := AFEWeightedLowWideStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2) χ j hj hx
  simpa only [inverse_coe T hT χ j hj x hx] using ExponentialFourierMoment.integrable_exp_inverse
    (by norm_num : (0:ℝ)<11/8) (differentiable_strip T χ j hj x hx) hbA hb

lemma integral_exp {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {b : ℝ} (hb : |b|<11/8) :
    (∫v : ℝ,(Real.exp (2*Real.pi*b*v):ℂ)*inverse T hT χ j hj x hx v)=weighted T χ j x ((b:ℂ)*I) := by
  obtain ⟨A,hA,hbA⟩ := AFEWeightedLowWideStrip.inverse_square_bound hT (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2) χ j hj hx
  simpa only [inverse_coe T hT χ j hj x hx] using ExponentialFourierMoment.integral_exp_inverse
    (by norm_num : (0:ℝ)<11/8) (differentiable_strip T χ j hj x hx) hbA hb

lemma integral_zero {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : (∫v : ℝ,inverse T hT χ j hj x hx v)=0 := by
  simpa [weighted_zero] using integral_exp T hT χ j hj x hx (b:=0) (by norm_num)

lemma cosh_decomposition {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (v : ℝ) :
    (Real.cosh (2*Real.pi*v):ℂ)*inverse T hT χ j hj x hx v=
      ((Real.exp (2*Real.pi*1*v):ℂ)*inverse T hT χ j hj x hx v+
        (Real.exp (2*Real.pi*(-1)*v):ℂ)*inverse T hT χ j hj x hx v)/2 := by
  rw [Real.cosh_eq]
  rw [show 2*Real.pi*(-1)*v=-(2*Real.pi*v) by ring]
  push_cast
  simp only [mul_one]
  ring

lemma integrable_cosh {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    Integrable (fun v : ℝ => (Real.cosh (2*Real.pi*v):ℂ)*inverse T hT χ j hj x hx v) := by
  simp_rw [cosh_decomposition]
  exact ((integrable_exp T hT χ j hj x hx (b:=1) (by norm_num)).add (integrable_exp T hT χ j hj x hx (b:= -1) (by norm_num))).div_const 2

/-- The actual zeros W(i)=W(-i)=0 give the extra absolutely convergent cosh cancellation. -/
theorem integral_cosh_zero {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    (∫v : ℝ,(Real.cosh (2*Real.pi*v):ℂ)*inverse T hT χ j hj x hx v)=0 := by
  simp_rw [cosh_decomposition]
  rw [integral_div,integral_add (integrable_exp T hT χ j hj x hx (b:=1) (by norm_num))
    (integrable_exp T hT χ j hj x hx (b:= -1) (by norm_num)),integral_exp T hT χ j hj x hx (by norm_num),integral_exp T hT χ j hj x hx (by norm_num)]
  simp [AFEWeightedLowWideStrip.weighted_I,AFEWeightedLowWideStrip.weighted_neg_I]

lemma cosh_le_exp (v : ℝ) : Real.cosh v≤Real.exp |v| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self v)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs v)
  linarith

lemma integrable_power {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    Integrable (fun v : ℝ => (Real.cosh (2*Real.pi*v))^(5/4:ℝ)*‖inverse T hT χ j hj x hx v‖) := by
  obtain ⟨C,hC,hb⟩ := decay T hT χ j hj x hx
  have hi := ExponentialFourierMoment.weighted_integrable (inverse T hT χ j hj x hx).continuous
    (show 2*Real.pi*(5/4:ℝ)<2*Real.pi*(11/8) by nlinarith [Real.pi_pos]) (by simpa only [neg_mul] using hb)
  apply hi.mono' (by
    have hc : Continuous (fun v : ℝ => (Real.cosh (2*Real.pi*v))^(5/4:ℝ)) := by fun_prop (disch := positivity)
    exact (hc.mul (inverse T hT χ j hj x hx).continuous.norm).aestronglyMeasurable)
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (Real.exp |2*Real.pi*v|)^(5/4:ℝ) := Real.rpow_le_rpow (Real.cosh_pos _).le (cosh_le_exp _) (by norm_num)
    _ = _ := by rw [←Real.exp_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos];congr 1;ring

end DirichletWeylBound.AFEWeightedLowFourier
