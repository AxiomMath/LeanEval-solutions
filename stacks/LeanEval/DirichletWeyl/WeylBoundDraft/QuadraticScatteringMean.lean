module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticScatteringScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCuspMeanZero

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticScatteringMean
open Complex MeasureTheory EisensteinContinuation EisensteinNonzeroContinuation
open EisensteinCriticalDomain QuadraticScatteringScalar
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual horizontal mean of the whole continued Eisenstein series. -/
lemma integral_continued (χ : DirichletCharacter ℂ q) (s : ℂ) {y : ℝ} (hy : 0<y) :
    (∫ x : ℝ in 0..1, continuedE χ s (x,y))=constantTerm χ s y := by
  have hn : IntervalIntegrable (fun x : ℝ => nonzeroPart χ s (x,y)) volume 0 1 :=
    (EisensteinStripGreen.continuous_x
    (EisensteinContinuedLaplacian.contDiffOn_nonzeroPart χ s).continuousOn hy).intervalIntegrable 0 1
  simp only [continuedE]
  rw [intervalIntegral.integral_add intervalIntegrable_const hn,
    EisensteinCuspMeanZero.integral_nonzeroPart χ s hy,add_zero,intervalIntegral.integral_const]
  simp

/-- The original critical constant coefficient has precisely the defined scattering scalar. -/
theorem critical_mean (χ : DirichletCharacter ℂ q) (t : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ x : ℝ in 0..1, continuedE χ (criticalPoint t) (x,y))=
      (y:ℂ)^(criticalPoint t)+scalar χ t*(y:ℂ)^(1-criticalPoint t) := by
  rw [integral_continued χ (criticalPoint t) hy]
  unfold constantTerm scalar
  rw [show 2*criticalPoint t-1=2*I*(t:ℂ) by unfold criticalPoint; ring]
  ring

/-- Actual original constant-mode consumer: exact mean, Hermitian scalar, and contraction. -/
theorem original_constant_mode (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (t : ℝ) (ht : t≠0)
    {y : ℝ} (hy : 0<y) :
    (∫ x : ℝ in 0..1, continuedE χ (criticalPoint t) (x,y))=
      (y:ℂ)^(criticalPoint t)+scalar χ t*(y:ℂ)^(1-criticalPoint t) ∧
    scalar χ (-t)=conj (scalar χ t) ∧
    ‖scalar χ t‖=(q.totient:ℝ)/(q:ℝ)*
      (∏ p∈q.primeFactors, ‖1-(p:ℂ)^(-(1+2*I*(t:ℂ)))‖⁻¹) ∧ ‖scalar χ t‖≤1 :=
  ⟨critical_mean χ t hy,scalar_conj χ hχ t ht,norm_eq χ hχ t ht,norm_le_one χ hχ t ht⟩

end DirichletWeylBound.QuadraticScatteringMean
