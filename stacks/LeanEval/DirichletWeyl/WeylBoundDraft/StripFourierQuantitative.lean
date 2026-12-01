module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripFourierDecay

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StripFourierQuantitative
open Complex MeasureTheory Set Filter StripFourierDecay
open scoped Topology FourierTransform

/-- Exponential Fourier decay comes from the two genuine shifted contours. -/
theorem decay_bound {f : ℂ→ℂ} {β A : ℝ} (hβ : 0≤β)
    (hf : DifferentiableOn ℂ f {z | |z.im|≤β})
    (hbound : ∀z : ℂ,|z.im|≤β→‖f z‖≤A/(1+|z.re|)^2) :
    ∀v : ℝ,‖(𝓕⁻ (slice f 0)) v‖≤(∫t : ℝ,A/(1+|t|)^2)*Real.exp (-2*Real.pi*β*|v|) := by
  let C : ℝ := ∫t : ℝ,A/(1+|t|)^2
  have hA : 0≤A := by have h := hbound 0 (by simpa using hβ); simpa using (norm_nonneg (f 0)).trans h
  have hC : 0≤C := integral_nonneg (fun t => by positivity)
  have hn (b v : ℝ) (hb : |b|≤β) : ‖(𝓕⁻ (slice f b)) v‖≤C := by
    rw [Real.fourierInv_eq']
    apply norm_integral_le_of_norm_le (HorizontalContourShift.inverse_square A).1
    filter_upwards [] with t
    have hh := hbound ((t:ℂ)+(b:ℂ)*I) (by simpa using hb)
    simpa [slice,norm_smul,Complex.norm_exp,RCLike.inner_apply] using hh
  intro v
  by_cases hv : 0≤v
  · rw [shift hβ hf hbound (show |β|≤β by simp [abs_of_nonneg hβ]) v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left (hn β v (by simp [abs_of_nonneg hβ])) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · rw [shift hβ hf hbound (show |-β|≤β by simp [abs_of_nonneg hβ]) v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_neg (lt_of_not_ge hv)]
    have he : -2*Real.pi*(-β)*v = -2*Real.pi*β*(-v) := by ring
    simpa only [he] using (mul_le_mul_of_nonneg_left (hn (-β) v (by simp [abs_of_nonneg hβ]))
      (Real.exp_pos (-2*Real.pi*(-β)*v)).le).trans_eq (mul_comm _ _)

end DirichletWeylBound.StripFourierQuantitative
