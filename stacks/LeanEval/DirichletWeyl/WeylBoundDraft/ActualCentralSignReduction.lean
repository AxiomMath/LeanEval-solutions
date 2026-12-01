module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCentralReality

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualCentralSignReduction
open Complex OriginalCubicSpectralBasis

/-- The remaining central sign theorem concerns only even vectors with nonzero first Fourier coefficient. -/
def EvenNonzeroSign : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀ (B : Basis χ) (k : B.ι),B.parity k=1 →
      OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0 →
      0≤(B.central k).re

/-- Actual odd central vanishing and actual zero-coefficient vanishing remove both degenerate branches. -/
theorem basis_nonnegative {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (B : Basis χ)
    (hs : ∀ k : B.ι,B.parity k=1 →
      OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0 →
      0≤(B.central k).re) (k : B.ι) : 0≤(B.central k).re := by
  obtain he|ho:=B.sign k
  · by_cases hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1=0
    · rw [OriginalMaassCentralReality.central_zero_of_rho1_zero hp B k hρ]
      exact le_rfl
    · exact hs k he hρ
  · rw [B.central_odd k ho]
    exact le_rfl

/-- The genuine even nonzero sign theorem supplies every actual basis central sign. -/
theorem all_nonnegative (hs : EvenNonzeroSign) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ (B : Basis χ) (k : B.ι),0≤(B.central k).re := by
  intro q inst χ hp B
  exact basis_nonnegative hp B (hs q χ hp B)

end DirichletWeylBound.ActualCentralSignReduction
