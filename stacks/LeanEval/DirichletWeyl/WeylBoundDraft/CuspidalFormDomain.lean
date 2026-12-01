module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalFormDomain
open CompactQuotientL2 EffectiveNebentypus
variable {q : ℕ} [NeZero q]

/-- The pullback of the unchanged cuspidal Hilbert subspace under the ORIGINAL form inclusion. -/
def closedGraph (χ : DirichletCharacter ℂ q) : ClosedSubmodule ℂ
    (AutomorphicClosedForm.FormDomain (character χ) (norm_character χ)) :=
  (CuspidalZeroModeClosed.closedSubmodule χ).comap
    (AutomorphicClosedForm.inclusion (character χ) (norm_character χ))

abbrev FormDomain (χ : DirichletCharacter ℂ q) := closedGraph χ

instance complete (χ : DirichletCharacter ℂ q) : CompleteSpace (FormDomain χ) := inferInstance

/-- This forgetful map preserves the original graph norm exactly. -/
def toOriginal (χ : DirichletCharacter ℂ q) : FormDomain χ →L[ℂ]
    AutomorphicClosedForm.FormDomain (character χ) (norm_character χ) :=
  (closedGraph χ).toSubmodule.subtypeL

def inclusion (χ : DirichletCharacter ℂ q) : FormDomain χ →L[ℂ] DomainL2 q :=
  (AutomorphicClosedForm.inclusion (character χ) (norm_character χ)).comp (toOriginal χ)

def gradient (χ : DirichletCharacter ℂ q) : FormDomain χ →L[ℂ] WeightedGradientL2.GradientSpace q :=
  (AutomorphicClosedForm.closedGradient (character χ) (norm_character χ)).comp (toOriginal χ)

theorem mem_iff (χ : DirichletCharacter ℂ q)
    (u : AutomorphicClosedForm.FormDomain (character χ) (norm_character χ)) :
    u ∈ closedGraph χ ↔ AutomorphicClosedForm.inclusion (character χ) (norm_character χ) u ∈
      CuspidalZeroModeClosed.closedSubmodule χ := Iff.rfl

theorem inclusion_mem (χ : DirichletCharacter ℂ q) (u : FormDomain χ) :
    inclusion χ u ∈ CuspidalZeroModeClosed.closedSubmodule χ := u.property

def cuspidalInclusion (χ : DirichletCharacter ℂ q) :
    FormDomain χ →L[ℂ] CuspidalZeroModeClosed.closedSubmodule χ :=
  (inclusion χ).codRestrict (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule
    (inclusion_mem χ)

theorem inclusion_injective (χ : DirichletCharacter ℂ q) : Function.Injective (inclusion χ) := by
  intro u v h
  apply Subtype.ext
  exact AutomorphicClosedForm.inclusion_injective (character χ) (norm_character χ) h

theorem graph_norm (χ : DirichletCharacter ℂ q) (u : FormDomain χ) :
    ‖u‖ ^ 2 = ‖inclusion χ u‖ ^ 2 + ‖gradient χ u‖ ^ 2 :=
  AutomorphicClosedForm.graph_norm (character χ) (norm_character χ) u.val

theorem inclusion_norm_le (χ : DirichletCharacter ℂ q) (u : FormDomain χ) :
    ‖inclusion χ u‖ ≤ ‖u‖ := by
  have h := graph_norm χ u
  nlinarith [sq_nonneg ‖gradient χ u‖, norm_nonneg u, norm_nonneg (inclusion χ u)]

theorem gradient_norm_le (χ : DirichletCharacter ℂ q) (u : FormDomain χ) :
    ‖gradient χ u‖ ≤ ‖u‖ := by
  have h := graph_norm χ u
  nlinarith [sq_nonneg ‖inclusion χ u‖, norm_nonneg u, norm_nonneg (gradient χ u)]

end DirichletWeylBound.CuspidalFormDomain
