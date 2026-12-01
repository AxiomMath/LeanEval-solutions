module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianVariation
open AdmissibleShortGaussianCutoff

/-- Sharp supremum and total variation of the actual fixed-cutoff Gaussian packet.
The Delta from physical differentiation cancels the scale of its true spectral decay. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (j l m : ℕ) :
    ∃ V : ℝ, 0<V ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A →
      (∀ v, ‖clipped χ j l m σ s T Δ b Y₁ Y₂ X a v‖ ≤ V*X^(-3/2 : ℝ)) ∧
      Integrable (deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a)) ∧
      (∫ v : ℝ, ‖deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) v‖) ≤ V*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortGaussianCutoff.exists_bound hA j l m
  let K := ∫ v : ℝ, ShortSmallTail.kernel v
  have hK : 0 ≤ K := integral_nonneg ShortSmallTail.kernel_nonneg
  refine ⟨C*(K+1),by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha
  have hΔ0 : 0<Δ := by linarith
  have hX0 : 0<X := by linarith
  have hDT' : Δ ≤ T := by nlinarith
  have hf := contDiff_clipped χ j l m σ hs hΔ hDT' hbt.le hX0 Y₁ Y₂ a
  have hmajor := (ShortSmallTail.integrable_scaled_kernel hΔ0).const_mul (C*Δ*X^(-3/2 : ℝ))
  have hbound (v : ℝ) : ‖deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) v‖ ≤
      C*Δ*X^(-3/2 : ℝ)*(1/(1+Δ*|v|)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using (hb χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha v).2
  have hi : Integrable (deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a)) :=
    hmajor.mono' (hf.continuous_deriv (by simp)).aestronglyMeasurable (Eventually.of_forall hbound)
  refine ⟨?_,hi,?_⟩
  · intro v
    exact ((hb χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha v).1).trans (by
      have hxp := Real.rpow_nonneg hX0.le (-3/2 : ℝ)
      exact mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C*(K+1)) hxp)
  · calc
      _ ≤ ∫ v : ℝ, C*Δ*X^(-3/2 : ℝ)*(1/(1+Δ*|v|)^2) := integral_mono hi.norm hmajor hbound
      _ = C*K*X^(-3/2 : ℝ) := by
        rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel hΔ0]
        dsimp [K]
        field_simp
      _ ≤ _ := by
        have hxp := Real.rpow_nonneg hX0.le (-3/2 : ℝ)
        exact mul_le_mul_of_nonneg_right (by nlinarith : C*K ≤ C*(K+1)) hxp

end DirichletWeylBound.AdmissibleShortGaussianVariation
