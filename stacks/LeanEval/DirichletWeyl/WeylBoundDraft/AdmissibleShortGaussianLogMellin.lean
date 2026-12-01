module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinVanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortGaussianLogMellin
open AdmissibleShortGaussianPhysical AdmissibleShortGaussianCutoff

/-- The actual spatially integrated corrected Gaussian packet satisfies the inner
logarithmic stationary estimate with its sharp spatial saving intact. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ X y R u v : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A →
      y≠0 → 0<R → R ≤ 1 → u<v → (∀ w∈uIcc u v, w≠0 ∧ |w| ≤ R) →
      ‖∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
        physical χ j l m σ s T Δ b Y₁ Y₂ X a w‖ ≤ C*X^(-3/2 : ℝ)*R/Real.sqrt |y| := by
  obtain ⟨V,hV,hvar⟩ := AdmissibleShortGaussianVariation.exists_bound hA j l m
  refine ⟨16*V*Real.cosh 1,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ X y R u v a hσ hs hΔ hDT hbt hX ha hy hR hR1 huv hw
  obtain ⟨hb,hi,hiv⟩ := hvar χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha
  have hDT' : Δ ≤ T := by nlinarith
  have hX0 : 0<X := by linarith
  have hsmooth := contDiff_clipped χ j l m σ hs hΔ hDT' hbt.le hX0 Y₁ Y₂ a
  have he : (∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
        physical χ j l m σ s T Δ b Y₁ Y₂ X a w)=
      ∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
        clipped χ j l m σ s T Δ b Y₁ Y₂ X a w := by
    apply intervalIntegral.integral_congr
    intro w hwu
    dsimp only
    rw [clipped_eq χ j l m σ s T Δ b Y₁ Y₂ X a ((hw w hwu).2.trans hR1)]
  rw [he]
  have h := CoshLogMellinVanDerCorput.interval_bound (T := -b) hy hR hR1 huv hw
    (hsmooth.of_le (by simp)) hi hb
  calc
    _ ≤ 8*(2*|y|/(Real.cosh 1^2*R^2))^(-1/2 : ℝ)*
        (V*X^(-3/2 : ℝ)+∫ w : ℝ, ‖deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) w‖) := h
    _ ≤ 8*(2*|y|/(Real.cosh 1^2*R^2))^(-1/2 : ℝ)*(V*X^(-3/2 : ℝ)+V*X^(-3/2 : ℝ)) := by gcongr
    _ ≤ 8*(Real.cosh 1*R/Real.sqrt |y|)*(V*X^(-3/2 : ℝ)+V*X^(-3/2 : ℝ)) := by
      gcongr
      exact CoshLogMellinVanDerCorput.decay_factor hy hR
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortGaussianLogMellin
