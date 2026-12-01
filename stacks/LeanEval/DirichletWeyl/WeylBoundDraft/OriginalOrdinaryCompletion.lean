module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaCharacter
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2CompletionAdapter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalOrdinaryCompletion
open Complex EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual original-even ordinary twist L-function agrees with the GL2 inverse-Gamma construction. -/
theorem LFunction_eq (hlam : 1/4≤lam) :
    OriginalTwistCompletion.LFunction χ u lam he 1=
      GL2GammaUncompletion.uncomplete χ (OrdinaryMaassParameter.parameter lam)
        (OriginalTwistCompletion.completed χ u lam he 1) := by
  unfold OriginalTwistCompletion.LFunction
  exact SelectedGammaCharacter.canonical_uncomplete χ hlam _

/-- The actual selected Mellin completion reconstructs with precisely the ordinary GL2 convention. -/
theorem completed_eq (hlam : 1/4≤lam) {s : ℂ} (hs : 0<s.re) :
    OriginalTwistCompletion.completed χ u lam he 1 s=
      GeneralGL2AFE.completed χ (OrdinaryMaassParameter.parameter lam)
        (OriginalTwistCompletion.LFunction χ u lam he 1) s := by
  rw [LFunction_eq χ u lam he hlam]
  exact (GL2CompletionAdapter.recomplete χ (OrdinaryMaassParameter.parameter lam) _ hs).symm

end DirichletWeylBound.OriginalOrdinaryCompletion
