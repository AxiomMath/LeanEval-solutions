module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonprincipalFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaFourthMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourthMomentLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedFourthMoment

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DirichletFourthMoment

open Complex MeasureTheory

/-- Uniform hybrid fourth moment of the genuine continued Dirichlet L-functions,
averaged over all characters, including imprimitive and principal characters. -/
theorem allCharacterFourthBound : FourthMomentLift.AllCharacterFourthBound :=
  FourthMomentLift.allCharacterFourthBound_of_inputs
    NonprincipalFourth.nonprincipalPrimitiveFourthBound ZetaFourthMoment.zetaFourthBound

/-- Four independently shifted and permuted Dirichlet factors obey the same moment strength. -/
theorem exists_mixed_fourth_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (v : Fin 4 → ℝ) (τ : Fin 4 → (DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q)),
      (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T,
        ∏ i : Fin 4, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖) ≤
        C * ((q : ℝ) * (T + ∑ i : Fin 4, |v i|)) ^ (1 + ε) :=
  MixedFourthMoment.exists_mixed_fourth_bound allCharacterFourthBound ε hε

end DirichletWeylBound.DirichletFourthMoment
