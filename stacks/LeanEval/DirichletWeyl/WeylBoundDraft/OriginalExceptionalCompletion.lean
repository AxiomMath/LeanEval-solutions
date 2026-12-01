module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalMaassParameter
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGL2Kernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaCharacter
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistCompletion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalExceptionalCompletion
open Complex EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Actual canonical selected uncompletion has the genuine real exceptional order. -/
theorem LFunction_eq (hlam : lam≤1/4) :
    OriginalTwistCompletion.LFunction χ u lam he 1=
      SelectedGammaUncompletion.uncomplete q (MellinParitySelection.odd (χ (-1)) 1)
        (ExceptionalMaassParameter.parameter lam:ℂ) (OriginalTwistCompletion.completed χ u lam he 1) := by
  unfold OriginalTwistCompletion.LFunction
  rw [ExceptionalMaassParameter.canonical_order hlam]

/-- The actual completion has exactly the real-order Gamma factors on their common right half-plane. -/
theorem completed_eq (hlam : lam≤1/4) {s : ℂ}
    (hs : |ExceptionalMaassParameter.parameter lam|<s.re) :
    OriginalTwistCompletion.completed χ u lam he 1 s=
      ExceptionalGL2AFE.completed χ (ExceptionalMaassParameter.parameter lam)
        (OriginalTwistCompletion.LFunction χ u lam he 1) s := by
  rw [LFunction_eq χ u lam he hlam]
  have h := SelectedGammaUncompletion.recomplete q (MellinParitySelection.odd (χ (-1)) 1)
    (ExceptionalMaassParameter.parameter lam:ℂ) (OriginalTwistCompletion.completed χ u lam he 1)
    (by simpa only [ofReal_re] using hs)
  simpa only [ExceptionalGL2AFE.completed,SelectedGammaCharacter.gammaPair,mul_assoc] using h.symm

end DirichletWeylBound.OriginalExceptionalCompletion
