module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedFrickeCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaUncompletion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistCompletion
open Complex UpperHalfPlane
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The exact Mellin completion of the finite original Gauss twist, with its actual parity and first coefficient. -/
def completed (c : ℂ) : ℂ → ℂ := SelectedFrickeCompletion.normalized
  (OriginalGaussTwist.function χ u lam he) q (OriginalHeckeCoefficients.coefficient χ u lam he 1)
  (MellinParitySelection.odd (χ (-1)) c)

/-- The genuine inverse-Gamma uncompletion. Its Gamma shift uses twist parity even when original parity is odd. -/
def LFunction (c : ℂ) : ℂ → ℂ := SelectedGammaUncompletion.uncomplete q
  (MellinParitySelection.odd (χ (-1)) c) (Complex.sqrt (1/4-(lam:ℂ))) (completed χ u lam he c)

/-- Actual vanishing of the finite geometric twist forces the whole selected completion to vanish. -/
lemma completed_of_zero (hG : OriginalGaussTwist.function χ u lam he=0) (c s : ℂ) :
    completed χ u lam he c s=0 := by
  unfold completed SelectedFrickeCompletion.normalized
  rw [hG]
  change _*MaassMellinCompletion.completed
    (SelfFrickeCompletion.profile (fun _ : ℍ => (0:ℂ)) _) _ _=0
  rw [SelectedFrickeCompletion.completed_zero,mul_zero]

/-- Actual twist vanishing also forces the selected L-function to vanish, including at Gamma zeros. -/
lemma LFunction_of_zero (hG : OriginalGaussTwist.function χ u lam he=0) (c s : ℂ) :
    LFunction χ u lam he c s=0 :=
  SelectedGammaUncompletion.zero_of_completed_zero _ _ _ _ _ (completed_of_zero χ u lam he hG c s)

end DirichletWeylBound.OriginalTwistCompletion
