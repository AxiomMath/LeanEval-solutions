module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalUniformCuspDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTranslationProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSmoothParityRepresentative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFiniteTranslation
open Complex UpperHalfPlane MeasureTheory Filter Asymptotics
open EffectiveNebentypus AutomorphicLaplacian CompactQuotientGreen
open FrickeSmoothRepresentative FiniteTranslationDecay
open scoped ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The canonical infinity representative has the original vector's genuine reflection parity. -/
lemma parity (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (c : ℂ)
    (hr : OriginalReflection.operator χ u.val=c • u.val) (z : ℍ) :
    function χ u lam he (UpperHalfPlane.J • z)=c*function χ u lam he z :=
  OriginalSmoothParityRepresentative.parity_of_ae χ u.val c hr _
    (continuous χ u lam he) (ae_eq χ u lam he hc) z

/-- Every actual finite weighted translate of the canonical original eigenvector is smooth. -/
lemma smooth {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) :
    ContDiffOn ℝ ∞ (coord (value w r (function χ u lam he))) CompactPoincareSeries.upper :=
  smooth_value w r (FrickeSmoothRepresentative.smooth χ u lam he)

/-- The all-horizontal-jet bounds of an original cusp eigenvector survive its actual finite sum. -/
lemma jets (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => value w r (function χ u lam he) (ofComplex (⟨a,y⟩:ℂ))) x‖≤
        C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨C,hC,hb⟩ := OriginalUniformCuspDecay.horizontal χ u lam he hc n
  exact norm_jet w r (FrickeSmoothRepresentative.smooth χ u lam he) n hC hb

/-- Both profiles of every actual finite translate have the original cusp's positive exponential rate. -/
lemma decay (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) :
    (SelfFrickeProfiles.axis (value w r (function χ u lam he)) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y))) ∧
    (SelfFrickeProfiles.horizontal (value w r (function χ u lam he)) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y))) :=
  FiniteTranslationProfiles.decay w r (FrickeSmoothRepresentative.smooth χ u lam he)
    (OriginalUniformCuspDecay.horizontal χ u lam he hc)

end DirichletWeylBound.OriginalFiniteTranslation
