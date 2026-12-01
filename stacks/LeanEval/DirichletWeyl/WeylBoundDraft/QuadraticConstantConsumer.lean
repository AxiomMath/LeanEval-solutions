module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticLogMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticConstantConsumer
open Complex MeasureTheory Set CompactQuotientL2 QuadraticConstantVector
open QuadraticConstantPairing QuadraticConstantProjection QuadraticLogMoment
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual incomplete series made from an ordinary compact logarithmic test, after constant removal. -/
def value (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : DomainL2 q :=
  subtracted χ (profile g) (continuous_profile g hg hs) (Real.exp_pos a) (support_profile g hs)

/-- Literal logarithmic moment coefficient of the genuine original constant projection. -/
theorem projection_log (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    projection q (PoincareDomainL2.value χ 0 (profile g) (continuous_profile g hg hs)
      (Real.exp_pos a) (support_profile g hs))=
      ((∫x : ℝ,(Real.exp (-x/2):ℂ)*g x)/(covolume q:ℂ)) • oneVector q := by
  rw [projection_poincare χ hχ,moment_profile]

/-- The actual constant-subtracted logarithmic incomplete series is orthogonal to one. -/
theorem orthogonal_log (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    inner ℂ (oneVector q) (value χ g hg hs)=0 :=
  QuadraticConstantProjection.orthogonal χ hχ _ _ _ _

theorem projection_value (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    projection q (value χ g hg hs)=0 :=
  projection_subtracted χ hχ _ _ _ _

/-- Original quotient Gram minus its exact constant-mode rank-one term. -/
theorem gram_log (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) {a b c d : ℝ}
    (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    inner ℂ (value χ h hh hhs) (value χ g hg hgs)=
      PoincareGram.gram χ 0 0 (profile g) (profile h)-
        (∫x : ℝ,(Real.exp (-x/2):ℂ)*g x)*conj (∫x : ℝ,(Real.exp (-x/2):ℂ)*h x)/(covolume q:ℂ) := by
  unfold value
  rw [QuadraticConstantProjection.gram χ hχ,moment_profile,moment_profile]

end DirichletWeylBound.QuadraticConstantConsumer
