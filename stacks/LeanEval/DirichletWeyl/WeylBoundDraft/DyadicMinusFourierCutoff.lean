module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicMinusFourierCutoff
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile DyadicFourierCutoff
open ActualMinusNonoscillatoryBound (minusResidual)

/-- The fixed dyadic window supplies every derivative required by the minus residual bound. -/
theorem exists_block_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      ‖minusResidual χ T d k e M C window‖/((q:ℝ)*C^2) ≤ K*T^26*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualMinusNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hj⟩ := exists_jet_bound 7
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
    window contDiff_window support_window J hJ.le hj

/-- The fixed dyadic window supplies every derivative required by the minus residual bound. -/
theorem exists_modulus_block_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      ‖minusResidual χ T d k e M C modulusWindow‖/((q:ℝ)*C^2) ≤ K*T^26*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualMinusNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hj⟩ := exists_modulus_jet_bound 7
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
    modulusWindow contDiff_modulusWindow support_modulusWindow J hJ.le hj

end DirichletWeylBound.DyadicMinusFourierCutoff
