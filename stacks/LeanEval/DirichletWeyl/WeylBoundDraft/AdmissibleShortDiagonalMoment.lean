module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFractionalMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDiagonalMoment
open Complex MeasureTheory DiagonalWeightSum

/-- The actual corrected NEWshort diagonal moment, retaining the spectral absolute-height factor. -/
def moment {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) : ℝ :=
  ∫t : ℝ,‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *diagonalSum χ t

/-- Genuine corrected NEWshort diagonal integrability and its fractional-height scale. -/
theorem exists_bound (θ : ℝ) (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ),
      1≤Δ → Δ≤T →
      Integrable (fun t : ℝ => ‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *diagonalSum χ t) ∧
      moment χ T Δ≤C*(q:ℝ)^θ*Δ*T^(1+θ) := by
  obtain ⟨A,hA,ha⟩ := DiagonalMoment.exists_tested_bound θ hθ
  obtain ⟨B,hB,hb⟩ := AdmissibleShortFractionalMoments.exists_bound
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro q inst χ T Δ hΔ hDT
  obtain ⟨hi,hbi⟩ := hb T Δ (1+θ) hΔ hDT (by linarith) (by linarith)
  obtain ⟨hint,hbound⟩ := ha q χ _ (AdmissibleShortTest.continuous_real T Δ).norm.aestronglyMeasurable
    (fun _ => norm_nonneg _) hi
  refine ⟨hint,hbound.trans ?_⟩
  calc
    _ ≤ (A*(q:ℝ)^θ)*(B*Δ*T^(1+θ)) := mul_le_mul_of_nonneg_left hbi (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortDiagonalMoment
