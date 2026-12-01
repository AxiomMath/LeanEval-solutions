module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseSeparatedDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledMomentEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundedPhaseMellin
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

/-- The full scalar spectral envelope has square-root L1 mass; no tail is discarded. -/
theorem exists_envelope_L1 : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    Integrable (fun t : ℝ => (1/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4) ∧
    (∫ t : ℝ, (1/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4) ≤ C*R^(1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := ScaledMomentEnvelope.exists_envelope_bound 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C*2,by positivity,?_⟩
  intro R hR
  simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using hb (fun _ => 1) continuous_const
    (fun _ => zero_le_one) 2 (by norm_num)
    (fun T _ => by simp only [intervalIntegral.integral_const,sub_neg_eq_add,smul_eq_mul,Real.rpow_one]; linarith) R hR

/-- A bounded multiplier in the true phase-separated integral costs only its supremum
and the square-root scalar envelope mass. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}, ContDiff ℝ ∞ G →
    (∀ i, 0 < a i) → Function.support G ⊆ box a b →
    ∀ {η : ℝ → ℂ} {l r : ℝ}, ContDiff ℝ ∞ η → 0 < l → Function.support η ⊆ Icc l r →
    (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
    ∀ (P : ℝ) (σ : Fin 4 → ℝ) (H : Space 4 → ℂ), Continuous H →
    ∀ B D E R : ℝ, 0 ≤ B → 0 ≤ D → 0 ≤ E → 1 ≤ R →
    (∀ u, ‖H u‖ ≤ D) → (∫ u : Space 4, ‖verticalSpectrum G σ u‖) ≤ B →
    (∀ t, ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)‖ ≤
      (E/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4) →
    ‖∫ u : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) σ u*H u‖ ≤
      C*B*D*E*R^(1/2:ℝ) := by
  obtain ⟨V,hV,hv⟩ := exists_envelope_L1
  refine ⟨(1+‖(2*π:ℂ)⁻¹‖)*V,by positivity,?_⟩
  intro G a b hG ha hs η l r hη hl hηs hone P σ H hH B D E R hB hD hE hR hHb hGB hg
  obtain ⟨hvi,hvb⟩ := hv R hR
  let v : ℝ → ℝ := fun t => (1/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4
  have hw := (integrable_verticalSpectrum hG ha hs σ).norm
  have hin (u : Space 4) :
      ‖∫ t : ℝ, OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)*
        H (PhaseIntegralShear.translate u t)‖ ≤ D*E*(V*R^(1/2:ℝ)) := by
    calc
      _ ≤ ∫ t : ℝ, (D*E)*v t := norm_integral_le_of_norm_le (hvi.const_mul (D*E))
        (Filter.Eventually.of_forall (fun t => by
          rw [norm_mul]
          calc
            _ ≤ ((E/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4)*D := mul_le_mul (hg t) (hHb _) (norm_nonneg _) (by positivity)
            _ = _ := by dsimp [v]; ring))
      _ = D*E*(∫ t : ℝ, v t) := integral_const_mul _ _
      _ ≤ D*E*(V*R^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hvb (by positivity)
  rw [CubicPhaseMellin.phase_mul_eq η P hone,
    PhaseSeparatedDual.integral_mul_ratio hG ha hs (CubicPhaseMellin.contDiff_phaseProfile hη P) hl
      ((CubicPhaseMellin.support_phaseProfile η P).trans hηs) σ hH hD 0 (by simpa using hHb),norm_mul]
  have hout : ‖∫ u : Space 4, verticalSpectrum G σ u * ∫ t : ℝ,
      OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)*H (PhaseIntegralShear.translate u t)‖ ≤
      (D*E*(V*R^(1/2:ℝ)))*B := by
    calc
      _ ≤ ∫ u : Space 4, (D*E*(V*R^(1/2:ℝ)))*‖verticalSpectrum G σ u‖ :=
        norm_integral_le_of_norm_le (hw.const_mul _) (Filter.Eventually.of_forall (fun u => by
          rw [norm_mul,mul_comm]
          exact mul_le_mul_of_nonneg_right (hin u) (norm_nonneg _)))
      _ = (D*E*(V*R^(1/2:ℝ)))*(∫ u : Space 4, ‖verticalSpectrum G σ u‖) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hGB (by positivity)
  calc
    _ ≤ ‖(2*π:ℂ)⁻¹‖*((D*E*(V*R^(1/2:ℝ)))*B) := mul_le_mul_of_nonneg_left hout (norm_nonneg _)
    _ ≤ (1+‖(2*π:ℂ)⁻¹‖)*((D*E*(V*R^(1/2:ℝ)))*B) := by gcongr; linarith [norm_nonneg ((2*π:ℂ)⁻¹)]
    _ = _ := by ring

end DirichletWeylBound.BoundedPhaseMellin
