module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusWideBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusNaturalKernelDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPlusGlobalBound
open Complex

/-- A single uniform bound holds for every positive Bessel argument, including the large regime. -/
theorem exists_transform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x‖ ≤
        C*T^8*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusWideBound.exists_transform_bound
  obtain ⟨C₂,hC₂,hb₂⟩ := PlusNaturalKernelDecay.exists_transform_decay 2
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  by_cases hxs : x ≤ 1
  · apply (hb₁ χ T y₁ y₂ x hT hy₁ hy₂ hx hxs).trans
    gcongr
    · linarith
    · norm_num
  · have hx1 : 1 ≤ x^(3/2:ℝ) := Real.one_le_rpow (le_of_not_ge hxs) (by norm_num)
    have hden : (y₁/T)^2*(y₂/T^2)^2 ≤ (1+y₁/T)^2*(1+y₂/T^2)^2 := by gcongr <;> linarith
    calc
      _ ≤ C₂*T^2/((1+y₁/T)^2*(1+y₂/T^2)^2) := hb₂ q χ T y₁ y₂ x hT hy₁ hy₂ hx
      _ ≤ C₂*T^2/((y₁/T)^2*(y₂/T^2)^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = C₂*T^8*y₁^(-2:ℝ)*y₂^(-2:ℝ) := by rw [Real.rpow_neg hy₁.le,Real.rpow_two,Real.rpow_neg hy₂.le,Real.rpow_two];field_simp
      _ ≤ (C₁+C₂)*T^8*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
        calc
          _ ≤ (C₁+C₂)*T^8*y₁^(-2:ℝ)*y₂^(-2:ℝ) := by gcongr;linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hx1

end DirichletWeylBound.CoupledPlusGlobalBound
