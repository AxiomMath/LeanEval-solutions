module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusNaturalKernelDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusNaturalKernelDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalKernelDecay
open Complex

/-- Both genuine spectral transforms decay in the natural GL2 scales with fixed polynomial losses. -/
theorem exists_pair_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
    1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x‖+‖CoupledMinusDecay.transform χ T y₁ y₂ x‖ ≤
        C*T^3*(1+1/x)/((1+y₁/T)^A*(1+y₂/T^2)^A) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := PlusNaturalKernelDecay.exists_transform_decay A
  obtain ⟨C₂,hC₂,hb₂⟩ := MinusNaturalKernelDecay.exists_transform_decay A
  have hK := LowMinusDecay.kernelDecayConstant_pos (show (0:ℝ)<1 by norm_num)
  refine ⟨C₁+C₂*LowMinusDecay.kernelDecayConstant 1,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0<T := by linarith
  have hp : T^2 ≤ T^3 := by nlinarith [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]
  have hd : 0≤(1+y₁/T)^A*(1+y₂/T^2)^A := by positivity
  have hp' : C₁*T^2 ≤ C₁*T^3*(1+1/x) := by
    calc
      _ ≤ C₁*T^3 := mul_le_mul_of_nonneg_left hp hC₁.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity : (0:ℝ)≤1/x))
  have hk := MinusNaturalKernelDecay.kernel_constant_le hx
  calc
    _ ≤ C₁*T^2/((1+y₁/T)^A*(1+y₂/T^2)^A)+
        C₂*LowMinusDecay.kernelDecayConstant x*T^3/((1+y₁/T)^A*(1+y₂/T^2)^A) :=
      add_le_add (hb₁ q χ T y₁ y₂ x hT hy₁ hy₂ hx) (hb₂ q χ T y₁ y₂ x hT hy₁ hy₂ hx)
    _ ≤ C₁*T^3*(1+1/x)/((1+y₁/T)^A*(1+y₂/T^2)^A)+
        C₂*(LowMinusDecay.kernelDecayConstant 1*(1+1/x))*T^3/((1+y₁/T)^A*(1+y₂/T^2)^A) := by
      exact add_le_add (div_le_div_of_nonneg_right hp' hd)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk hC₂.le) (by positivity)) hd)
    _ = _ := by ring

end DirichletWeylBound.NaturalKernelDecay
