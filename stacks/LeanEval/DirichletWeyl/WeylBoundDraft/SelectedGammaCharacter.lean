module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaUncompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinParitySelection
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaUncompletion
import all LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaUncompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrdinaryMaassParameter

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SelectedGammaCharacter
open Complex SelectedGammaUncompletion
variable {q : ℕ}

/-- Original-even parity selects exactly the character's Gamma factor. -/
theorem gammaFactor (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Gammaℝ (s+shift (MellinParitySelection.odd (χ (-1)) 1))=χ.gammaFactor s := by
  classical
  by_cases hχ : χ.Even
  · have h : χ (-1)=1 := hχ
    simp [shift,MellinParitySelection.odd,h,DirichletCharacter.gammaFactor,hχ]
  · have h : χ (-1)≠1 := hχ
    simp [shift,MellinParitySelection.odd,h,DirichletCharacter.gammaFactor,hχ]

/-- The selected pair for an original-even vector agrees with the character pair at any order. -/
theorem gammaPair (χ : DirichletCharacter ℂ q) (s ν : ℂ) :
    SelectedGammaUncompletion.gammaPair (MellinParitySelection.odd (χ (-1)) 1) ν s=
      χ.gammaFactor (s+ν)*χ.gammaFactor (s-ν) := by
  unfold SelectedGammaUncompletion.gammaPair
  rw [show s+shift (MellinParitySelection.odd (χ (-1)) 1)+ν=
      (s+ν)+shift (MellinParitySelection.odd (χ (-1)) 1) by ring,
    show s+shift (MellinParitySelection.odd (χ (-1)) 1)-ν=
      (s-ν)+shift (MellinParitySelection.odd (χ (-1)) 1) by ring,
    gammaFactor,gammaFactor]

/-- The genuinely selected uncompletion is the GL2 uncompletion for ordinary original-even vectors. -/
theorem uncomplete (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ) (s : ℂ) :
    SelectedGammaUncompletion.uncomplete q (MellinParitySelection.odd (χ (-1)) 1) (I*t) Λ s=
      GL2GammaUncompletion.uncomplete χ t Λ s := by
  unfold SelectedGammaUncompletion.uncomplete GL2GammaUncompletion.uncomplete
  rw [show s+shift (MellinParitySelection.odd (χ (-1)) 1)+I*t=
      (s+I*t)+shift (MellinParitySelection.odd (χ (-1)) 1) by ring,
    show s+shift (MellinParitySelection.odd (χ (-1)) 1)-I*t=
      (s-I*t)+shift (MellinParitySelection.odd (χ (-1)) 1) by ring,
    gammaFactor,gammaFactor]

/-- Canonical actual square-root order gives the same entire L-function as the ordinary GL2 adapter. -/
theorem canonical_uncomplete (χ : DirichletCharacter ℂ q) {lam : ℝ} (hlam : 1/4≤lam)
    (Λ : ℂ → ℂ) :
    SelectedGammaUncompletion.uncomplete q (MellinParitySelection.odd (χ (-1)) 1)
      (Complex.sqrt (1/4-(lam:ℂ))) Λ=
      GL2GammaUncompletion.uncomplete χ (OrdinaryMaassParameter.parameter lam) Λ := by
  rw [OrdinaryMaassParameter.canonical_order hlam]
  exact funext (uncomplete χ (OrdinaryMaassParameter.parameter lam) Λ)

end DirichletWeylBound.SelectedGammaCharacter
