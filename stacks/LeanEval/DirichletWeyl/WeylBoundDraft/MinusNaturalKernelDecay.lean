module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2NaturalScaleDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MinusNaturalKernelDecay
open Complex MeasureTheory Filter LowMinusDecay

/-- Natural GL2 scales are paid by a scaled low-test moment inside the actual minus integral. -/
lemma exists_integrand_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ),
    1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledMinusDecay.integrand χ T y₁ y₂ x t‖ ≤
        (C*kernelDecayConstant x/((1+y₁/T)^A*(1+y₂/T^2)^A))*scaledLowMomentIntegrand T (3*A) t := by
  obtain ⟨C₁,hC₁,hb₁⟩ := GL2NaturalScaleDecay.exists_scaled_deriv 1 (by norm_num) 0 A
  obtain ⟨C₂,hC₂,hb₂⟩ := GL2NaturalScaleDecay.exists_scaled_deriv 2 (by norm_num) 0 A
  refine ⟨decayTradeConstant 0*C₁*C₂,by exact mul_pos (mul_pos (decayTradeConstant_pos 0) hC₁) hC₂,?_⟩
  intro q χ T y₁ y₂ x t hT hy₁ hy₂ hx
  have hT0 : 0<T := by linarith
  have hd : 0<(1+y₁/T)^A*(1+y₂/T^2)^A := by positivity
  have hK := kernelDecayConstant_pos hx
  have hD₀ := decayTradeConstant_pos 0
  have hm₀ : 0≤scaledLowMomentIntegrand T 0 t := by unfold scaledLowMomentIntegrand;positivity
  have h₁ := hb₁ q χ T t y₁ hT hy₁
  have h₂ := hb₂ q χ T t y₂ hT hy₂
  simp only [pow_one,pow_zero,one_mul,iteratedDeriv_zero] at h₁ h₂
  have hbase := CoupledMinusDecay.norm_low_integrand_decay_abs_le 0 hT hx t
  simp only [pow_zero,div_one] at hbase
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  rw [CoupledMinusDecay.integrand,norm_mul,norm_mul]
  calc
    _ = ‖MinusBesselTransform.integrand (fun u => SpectralTest.lowTest T (u : ℂ)) x t‖ *
        ((1+y₁/T)^A*‖GL2AFEWeight.weight χ 1 t y₁‖)*
        ((1+y₂/T^2)^A*‖GL2AFEWeight.weight χ 2 t y₂‖) := by ring
    _ ≤ ((kernelDecayConstant x*decayTradeConstant 0)*scaledLowMomentIntegrand T 0 t)*
        (C₁*(1+|t|/T)^A)*(C₂*(1+|t|/T)^(2*A)) := by gcongr
    _ = _ := by
      simp only [scaledLowMomentIntegrand,pow_zero,mul_one]
      rw [show 3*A=A+2*A by omega,pow_add]
      ring

/-- Actual full-real minus transform, with explicit small-Bessel-argument loss. -/
theorem exists_transform_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
    1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖ ≤
        C*kernelDecayConstant x*T^3/((1+y₁/T)^A*(1+y₂/T^2)^A) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_decay A
  refine ⟨C*lowMomentConstant (3*A),mul_pos hC (lowMomentConstant_pos _),?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0<T := by linarith
  have hK := kernelDecayConstant_pos hx
  have hn := norm_integral_le_of_norm_le
    ((integrable_scaledLowMomentIntegrand hT (3*A)).const_mul
      (C*kernelDecayConstant x/((1+y₁/T)^A*(1+y₂/T^2)^A)))
    (Eventually.of_forall (fun t => hb q χ T y₁ y₂ x t hT hy₁ hy₂ hx))
  rw [integral_const_mul] at hn
  calc
    _ ≤ (C*kernelDecayConstant x/((1+y₁/T)^A*(1+y₂/T^2)^A))*(lowMomentConstant (3*A)*T^3) :=
      hn.trans (mul_le_mul_of_nonneg_left (integral_scaledLowMoment_le hT (3*A)) (by positivity))
    _ = _ := by ring

lemma kernel_constant_le {x : ℝ} (hx : 0<x) :
    kernelDecayConstant x ≤ kernelDecayConstant 1*(1+1/x) := by
  unfold kernelDecayConstant
  rw [div_one]
  have hi : 0≤1/x := by positivity
  have hp : 0≤2*Real.pi := by positivity
  have hh : 1+2*Real.pi/x ≤ (1+2*Real.pi)*(1+1/x) := by
    rw [show (2*Real.pi)/x=(2*Real.pi)*(1/x) by ring]
    nlinarith
  calc
    _ ≤ (2*Real.exp 1)*((1+2*Real.pi)*(1+1/x)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end DirichletWeylBound.MinusNaturalKernelDecay
