module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalContourShift
public import Mathlib.Analysis.Fourier.Inversion

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StripFourierDecay
open Complex MeasureTheory Set Filter
open scoped Topology FourierTransform

def slice (f : ℂ→ℂ) (b : ℝ) (t : ℝ) : ℂ := f ((t:ℂ)+(b:ℂ)*I)
def kernel (f : ℂ→ℂ) (v : ℝ) (z : ℂ) : ℂ := f z*Complex.exp (I*z*(2*Real.pi*v))

lemma norm_kernel (f : ℂ→ℂ) (v : ℝ) (z : ℂ) :
    ‖kernel f v z‖=‖f z‖*Real.exp (-2*Real.pi*v*z.im) := by
  rw [kernel,norm_mul,Complex.norm_exp]
  congr 2
  simp [mul_re,mul_im]
  ring

lemma kernel_line (f : ℂ→ℂ) (v b t : ℝ) :
    kernel f v ((t:ℂ)+(b:ℂ)*I)=
      (Real.exp (-2*Real.pi*b*v):ℂ)*(slice f b t*Complex.exp (I*(t:ℂ)*(2*Real.pi*v))) := by
  have he : I*((t:ℂ)+(b:ℂ)*I)*(2*Real.pi*v)=
      ((-2*Real.pi*b*v:ℝ):ℂ)+I*(t:ℂ)*(2*Real.pi*v) := by
    push_cast
    linear_combination b*(2*Real.pi*v)*Complex.I_sq
  rw [kernel,he,Complex.exp_add,←Complex.ofReal_exp]
  unfold slice
  ring

lemma line_eq_inverse (f : ℂ→ℂ) (v b : ℝ) :
    HorizontalContourShift.line (kernel f v) b=(Real.exp (-2*Real.pi*b*v):ℂ)*(𝓕⁻ (slice f b)) v := by
  simp_rw [HorizontalContourShift.line,kernel_line]
  rw [integral_const_mul,Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [RCLike.inner_apply,conj_trivial,smul_eq_mul]
  rw [mul_comm (Complex.exp _) (slice f b t)]
  congr 2
  push_cast
  ring

lemma continuous_slice {f : ℂ→ℂ} {β b : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β}) (hb : |b|≤β) : Continuous (slice f b) := by
  apply hf.continuousOn.comp_continuous (by fun_prop)
  intro t
  simpa using hb

lemma integrable_slice {f : ℂ→ℂ} {β A b : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|≤β) :
    Integrable (slice f b) := by
  apply (HorizontalContourShift.inverse_square A).1.mono' (continuous_slice hf hb).aestronglyMeasurable
  filter_upwards [] with t
  simpa [slice] using hbound ((t:ℂ)+(b:ℂ)*I) (by simpa using hb)

/-- A genuine rectangle contour shift of the inverse Fourier integral. -/
theorem shift {f : ℂ→ℂ} {β A b : ℝ} (hβ : 0≤β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|≤β) (v : ℝ) :
    (𝓕⁻ (slice f 0)) v=(Real.exp (-2*Real.pi*b*v):ℂ)*(𝓕⁻ (slice f b)) v := by
  have hA : 0≤A := by have h := hbound 0 (by simpa using hβ); simpa using (norm_nonneg (f 0)).trans h
  have hy (y : ℝ) (hy : y∈uIcc (0:ℝ) b) : |y|≤β := by
    apply abs_le.mpr
    rcases (mem_uIcc.mp hy) with h | h <;> constructor <;> linarith [abs_le.mp hb]
  let B : ℝ := A*Real.exp (2*Real.pi*|v| *β)
  obtain ⟨hi,ht,hbot⟩ := HorizontalContourShift.inverse_square B
  have he := HorizontalContourShift.line_eq_of_majorant (kernel f v) 0 b
    (by
      apply DifferentiableOn.mul (hf.mono (fun z hz => hy z.im hz))
      fun_prop) (fun t : ℝ => B/(1+|t|)^2) hi
    (by
      intro y hy' t
      rw [norm_kernel]
      have h := hbound ((t:ℂ)+(y:ℂ)*I) (by simpa using hy y hy')
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,add_zero] at h
      have hp : -2*Real.pi*v*y≤2*Real.pi*|v| *β := by
        have hvy := neg_le_abs (v*y)
        rw [abs_mul] at hvy
        nlinarith [mul_le_mul_of_nonneg_left (hy y hy') (abs_nonneg v),Real.pi_pos]
      simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
      calc
        _ ≤ (A/(1+|t|)^2)*Real.exp (2*Real.pi*|v| *β) :=
          mul_le_mul h (Real.exp_le_exp.mpr hp) (Real.exp_pos _).le (by positivity)
        _ = _ := by dsimp [B];ring) ht hbot
  simpa only [line_eq_inverse,mul_zero,zero_mul,Real.exp_zero,ofReal_one,one_mul] using he

lemma inverse_shift {f : ℂ→ℂ} {β A b : ℝ} (hβ : 0≤β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) (hb : |b|≤β) (v : ℝ) :
    (𝓕⁻ (slice f b)) v=(Real.exp (2*Real.pi*b*v):ℂ)*(𝓕⁻ (slice f 0)) v := by
  rw [shift hβ hf hbound hb v,←mul_assoc,←ofReal_mul,←Real.exp_add]
  simp

/-- Exponential Fourier decay comes from the two genuine shifted contours. -/
theorem decay {f : ℂ→ℂ} {β A : ℝ} (hβ : 0≤β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) :
    ∃C : ℝ,0≤C ∧ ∀v : ℝ,‖(𝓕⁻ (slice f 0)) v‖≤C*Real.exp (-2*Real.pi*β*|v|) := by
  let C : ℝ := ∫t : ℝ,A/(1+|t|)^2
  have hA : 0≤A := by have h := hbound 0 (by simpa using hβ); simpa using (norm_nonneg (f 0)).trans h
  have hC : 0≤C := integral_nonneg (fun t => by positivity)
  have hn (b v : ℝ) (hb : |b|≤β) : ‖(𝓕⁻ (slice f b)) v‖≤C := by
    rw [Real.fourierInv_eq']
    apply norm_integral_le_of_norm_le (HorizontalContourShift.inverse_square A).1
    filter_upwards [] with t
    have hh := hbound ((t:ℂ)+(b:ℂ)*I) (by simpa using hb)
    simpa [slice,norm_smul,Complex.norm_exp,RCLike.inner_apply] using hh
  refine ⟨C,hC,fun v => ?_⟩
  by_cases hv : 0≤v
  · rw [shift hβ hf hbound (show |β|≤β by simp [abs_of_nonneg hβ]) v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left (hn β v (by simp [abs_of_nonneg hβ])) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · rw [shift hβ hf hbound (show |-β|≤β by simp [abs_of_nonneg hβ]) v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_neg (lt_of_not_ge hv)]
    have he : -2*Real.pi*(-β)*v = -2*Real.pi*β*(-v) := by ring
    simpa only [he] using (mul_le_mul_of_nonneg_left (hn (-β) v (by simp [abs_of_nonneg hβ]))
      (Real.exp_pos (-2*Real.pi*(-β)*v)).le).trans_eq (mul_comm _ _)

end DirichletWeylBound.StripFourierDecay
