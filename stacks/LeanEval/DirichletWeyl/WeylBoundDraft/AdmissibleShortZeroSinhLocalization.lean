module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSinhTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
namespace DirichletWeylBound.AdmissibleShortZeroSinhLocalization
open AdmissibleShortZeroSinhTransform

/-- Arbitrary power saving for the original short MINUS transform outside its resonance interval. -/
theorem exists_jet_decay (δ B : ℝ) (hδ : 0<δ) (l m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ),
    1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → (x<T ∨ 4*T<x) →
    ‖jet χ l m T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨R,hR,hR1,hcosh⟩ := ShortSinhReciprocal.exists_radius
  obtain ⟨n,hn⟩ := ShortSmallScale.exists_order (2*δ) B (by positivity)
  obtain ⟨C,hC,hc⟩ := exists_geometric_bound n l m hR hR1 hcosh
  refine ⟨C*(1+1/R^n),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hcase
  have hH : 1≤T^δ := Real.one_le_rpow hT hδ.le
  have hD : 1≤Δ := hH.trans hΔ
  have hD0 : 0≤Δ := by linarith
  have hT0 : 0≤T := by linarith
  have hDT' : Δ≤T := by nlinarith
  have hrem := ShortSinhScale.remainder n hH hΔ hDT hR
  have hbound := hc χ T Δ y₁ y₂ x hD hDT hy₁ hy₂ (by simpa only [abs_of_pos hx] using hcase)
  have hp : T^2/(T^δ)^n≤T^(-B) := by
    simpa only [show (2*δ)/2=δ by ring] using ShortSmallScale.power_absorption hT hn
  calc
    _ ≤ C*Δ*T*((1+1/R^n)/(T^δ)^n) := hbound.trans (mul_le_mul_of_nonneg_left hrem (by positivity))
    _ ≤ C*T^2*((1+1/R^n)/(T^δ)^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        C*Δ*T ≤ C*T*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDT' hC.le) hT0
        _ = _ := by ring
    _ = (C*(1+1/R^n))*(T^2/(T^δ)^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- The literal original normalized MINUS transform, with a uniform constant chosen first. -/
theorem exists_actual_decay (δ B : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ),
    1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → (x<T ∨ 4*T<x) →
    ‖AdmissibleShortTransform.transform χ true T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := exists_jet_decay δ B hδ 0 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hcase
  have hD : 1≤Δ := (Real.one_le_rpow hT hδ.le).trans hΔ
  have hDT' : Δ≤T := by nlinarith
  rw [←zero_eq_actual χ hD hDT' hy₁ hy₂ hx]
  exact hc χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hcase

end DirichletWeylBound.AdmissibleShortZeroSinhLocalization
