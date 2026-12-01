module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwist
open Complex UpperHalfPlane MeasureTheory Filter Asymptotics
open EffectiveNebentypus AutomorphicLaplacian CompactQuotientGreen
open scoped ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual finite Gauss twist of the canonical genuine original cusp eigenvector. -/
def function : ℍ → ℂ := GaussTwist.apply χ (FrickeSmoothRepresentative.function χ u lam he)

/-- Match the literal Gauss sum to the finite-translation analysis, including its exact normalization. -/
lemma eq_value : function χ u lam he = FiniteTranslationDecay.value
    (fun a : ZMod q => (GaussTwist.tau χ⁻¹)⁻¹*χ⁻¹ a)
    (fun a : ZMod q => (a.val:ℝ)/(q:ℝ)) (FrickeSmoothRepresentative.function χ u lam he) := by
  funext z
  simp only [function,GaussTwist.apply,GaussTwist.sum,FiniteTranslationDecay.value,Finset.mul_sum,mul_assoc]

/-- Smoothness is constructed for the actual original finite twist. -/
lemma smooth : ContDiffOn ℝ ∞ (coord (function χ u lam he)) CompactPoincareSeries.upper := by
  rw [eq_value]
  exact OriginalFiniteTranslation.smooth χ u lam he _ _

lemma continuous : Continuous (function χ u lam he) :=
  continuous_of_coord (smooth χ u lam he).continuousOn

/-- Every horizontal jet of the actual original twist has uniform positive-rate exponential decay. -/
lemma jets (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => function χ u lam he (ofComplex (⟨a,y⟩:ℂ))) x‖≤
        C*Real.exp (-(Real.pi/4)*y) := by
  rw [eq_value]
  exact OriginalFiniteTranslation.jets χ u lam he hc _ _ n

/-- Actual axis and horizontal derivative exponential decay, ready for the geometric Fricke identity. -/
lemma decay (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    (SelfFrickeProfiles.axis (function χ u lam he) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y))) ∧
    (SelfFrickeProfiles.horizontal (function χ u lam he) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y))) := by
  rw [eq_value]
  exact OriginalFiniteTranslation.decay χ u lam he hc _ _

end DirichletWeylBound.OriginalGaussTwist
