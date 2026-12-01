module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryComplementGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpatialComplementPower
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialUniformJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortResidualPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshPowerIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialComplement
open Complex Real Set MeasureTheory CoupledPoissonWeight

lemma moving_parameters (s X v : ℝ)(m : Fin 3→ℝ) :
    StationaryComplementGeometry.parameters s (X*Real.cosh v) m=
      AdmissibleShortResidualPhase.moving (StationaryComplementGeometry.parameters s X m) v := by
  funext i
  simp [StationaryComplementGeometry.parameters,AdmissibleShortResidualPhase.moving,div_div]

/-- The original complementary spatial summand, before any Gaussian chart. -/
def remainder {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  StationaryComplementGeometry.remainder s (X*Real.cosh v) 1 m
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

lemma remainder_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    remainder χ T Δ Y₁ Y₂ s X m v=
      (1-(StationaryFrequencyCutoff.theta
        (AdmissibleShortResidualPhase.moving (StationaryComplementGeometry.parameters s X m) v):ℂ))*
      TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  rw [remainder,StationaryComplementGeometry.remainder,moving_parameters]

/-- Genuine amplitude jets give all-order full-frequency decay, uniformly in every original parameter. -/
theorem exists_frequency_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → ∀v : ℝ,
      ‖remainder χ T Δ Y₁ Y₂ s X m v‖≤
        C*(1/OffstationaryIntegral.frequencyScale (X*Real.cosh v) m)^N := by
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound N
  obtain ⟨D,hD,hDb⟩ := StationaryComplementGeometry.exists_bound N
  refine ⟨D*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v
  simpa only [remainder,abs_one] using hDb s (X*Real.cosh v) 1 m hs (mul_pos hX (Real.cosh_pos v)) one_ne_zero
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)
    (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v) A hA.le
    (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)

/-- The N+2 true spatial IBP order yields arbitrary X-saving with a globally integrable v-envelope. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 1≤X → ∀v : ℝ,
      ‖remainder χ T Δ Y₁ Y₂ s X m v‖≤C*X^(-(N:ℝ))*(Real.cosh v)^(-3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_frequency_bound (N+2)
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v
  apply (hb χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs (by linarith) v).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply SpatialComplementPower.envelope N hX (Real.one_le_cosh v)
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>abs_nonneg (m i)))

end DirichletWeylBound.AdmissibleShortSpatialComplement
