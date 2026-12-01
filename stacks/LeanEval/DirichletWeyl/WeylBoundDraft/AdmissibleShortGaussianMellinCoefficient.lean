module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianMellinCoefficient
open AdmissibleShortGaussianPhysical ExponentialPhaseMellin

/-- Actual scalar multiplier times the true spatially integrated Gaussian packet. -/
def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (η : ℝ → ℂ)
    (P σ s T Δ b Y₁ Y₂ X y u v : ℝ) (a : Fin 3 → ℝ) : ℂ :=
  ShortExponentialMultiplier.kernel η P y*
    ∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
      physical χ j l m σ s T Δ b Y₁ Y₂ X a w

/-- Two genuine stationary square-root gains after spatial Gaussian integration. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (j l m : ℕ)
    {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ B : ℝ, 0 ≤ B → (∀ k ≤ 5, ∀ z∈Icc u₀ u₁, ‖iteratedDeriv k (logAmplitude η) z‖ ≤ B) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (P σ s T Δ b Y₁ Y₂ X y R u v : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A →
      y≠0 → 0<R → R ≤ 1 → u<v → (∀ w∈uIcc u v, w≠0 ∧ |w| ≤ R) →
      ‖coefficient χ j l m η P σ s T Δ b Y₁ Y₂ X y u v a‖ ≤ C*B*X^(-3/2 : ℝ)*R/|y| := by
  obtain ⟨C₁,hC₁,h₁⟩ := ShortExponentialMultiplier.exists_sqrt_bound hu
  obtain ⟨C₂,hC₂,h₂⟩ := AdmissibleShortGaussianLogMellin.exists_bound hA j l m
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro η hη heta B hB hjet q χ P σ s T Δ b Y₁ Y₂ X y R u v a hσ hs hΔ hDT hbt hX ha hy hR hR1 huv hw
  have h := ShortMellinCoefficient.norm_product_le (by positivity : 0 ≤ C₁*B) hy
    (h₁ η hη heta P y B hB hjet)
    (h₂ χ σ s T Δ b Y₁ Y₂ X y R u v a hσ hs hΔ hDT hbt hX ha hy hR hR1 huv hw)
  exact h.trans_eq (by ring)

/-- Sharp X^(-3/2)/T for the literal Gaussian Mellin coefficient under explicit stationary ranges. -/
theorem exists_stationary_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (j l m : ℕ)
    {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ B : ℝ, 0 ≤ B → (∀ k ≤ 5, ∀ z∈Icc u₀ u₁, ‖iteratedDeriv k (logAmplitude η) z‖ ≤ B) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (P σ s T Δ b Y₁ Y₂ X y R u v D c : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A →
      0<R → R ≤ 1 → u<v → (∀ w∈uIcc u v, w≠0 ∧ |w| ≤ R) →
      0 ≤ D → 0<c → R ≤ D*T/X → c*T^2/X ≤ |y| →
      ‖coefficient χ j l m η P σ s T Δ b Y₁ Y₂ X y u v a‖ ≤
        C*B*(D/c)*X^(-3/2 : ℝ)/T := by
  obtain ⟨C,hC,hb⟩ := exists_bound hA j l m hu
  refine ⟨C,hC,?_⟩
  intro η hη heta B hB hjet q χ P σ s T Δ b Y₁ Y₂ X y R u v D c a hσ hs hΔ hDT hbt hX ha hR hR1 huv hw hD hc hRadius hFreq
  have hT : 0<T := by nlinarith
  have hX0 : 0<X := by linarith
  have hy0 : 0 < |y| := (show 0<c*T^2/X by positivity).trans_le hFreq
  have h := hb η hη heta B hB hjet χ P σ s T Δ b Y₁ Y₂ X y R u v a hσ hs hΔ hDT hbt hX ha
    (abs_pos.mp hy0) hR hR1 huv hw
  calc
    _ ≤ C*B*X^(-3/2 : ℝ)*R/|y| := h
    _ = C*B*X^(-3/2 : ℝ)*(R/|y|) := by ring
    _ ≤ C*B*X^(-3/2 : ℝ)*((D/c)/T) := mul_le_mul_of_nonneg_left
      (ShortMellinCoefficient.stationary_scale hT hX0 hD hc hRadius hFreq) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortGaussianMellinCoefficient
