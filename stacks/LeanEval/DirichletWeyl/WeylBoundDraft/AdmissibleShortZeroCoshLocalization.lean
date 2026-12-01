module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroCoshTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
namespace DirichletWeylBound.AdmissibleShortZeroCoshLocalization
open AdmissibleShortZeroCoshTransform

/-- Arbitrary power saving below the natural short-transform argument. -/
theorem exists_jet_decay (κ δ B : ℝ) (hκ : 0<κ) (hκδ : κ≤δ) (l m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ),
    1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x≤Δ*T^(1-κ) →
    ‖jet χ l m T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨n,hn⟩ := ShortSmallScale.exists_order κ B hκ
  obtain ⟨C,hC,hc⟩ := exists_geometric_bound n l m
  refine ⟨C*(3^n+1),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  obtain ⟨hH,hHD,hxH⟩ := ShortSmallScale.power_scale_hypotheses hκ hκδ hT hΔ hxT
  obtain ⟨hR,hR1,_⟩ := ShortSmallScale.scale_geometry hH hHD hDT hx.le hxH
  have hD : 1≤Δ := hH.trans hHD
  have hD0 : 0≤Δ := by linarith
  have hT0 : 0≤T := by linarith
  have hDT' : Δ≤T := by nlinarith
  have hrem := ShortSmallScale.scale_remainder n hH hHD hDT hx.le hxH
  have hbound := hc χ T Δ y₁ y₂ x (T^(κ/2)/Δ) hD hDT hy₁ hy₂ hR hR1
  rw [abs_of_pos hx] at hbound
  calc
    _ ≤ C*Δ*T*((3^n+1)/(T^(κ/2))^n) := hbound.trans (mul_le_mul_of_nonneg_left hrem (by positivity))
    _ ≤ C*T^2*((3^n+1)/(T^(κ/2))^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        C*Δ*T ≤ C*T*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDT' hC.le) hT0
        _ = _ := by ring
    _ = (C*(3^n+1))*(T^2/(T^(κ/2))^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ShortSmallScale.power_absorption hT hn) (by positivity)

/-- Order-zero statement for the literal original PLUS Bessel transform. -/
theorem exists_decay (κ δ B : ℝ) (hκ : 0<κ) (hκδ : κ≤δ) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ),
    1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x≤Δ*T^(1-κ) →
    ‖AdmissibleShortTransform.transform χ false T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := exists_jet_decay κ δ B hκ hκδ 0 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  have hD : 1≤Δ := (Real.one_le_rpow hT (by linarith : 0≤δ)).trans hΔ
  have hDT' : Δ≤T := by nlinarith
  rw [← zero_eq_actual χ hD hDT' hy₁ hy₂ hx]
  exact hc χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT

end DirichletWeylBound.AdmissibleShortZeroCoshLocalization
