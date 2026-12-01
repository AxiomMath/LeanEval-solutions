module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualCentralSignReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalLowReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortReduction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreeMomentSigns
open Complex OriginalCubicSpectralBasis

/-- Only the levels present in the exact immutable benchmark are needed. -/
def EvenNonzeroSign : Prop :=
  ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive→
    ∀ (B : Basis χ) (k : B.ι),B.parity k=1→
      OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0→
      0≤(B.central k).re

def CentralNonnegative : Prop :=
  ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive→
    ∀ (B : Basis χ) (k : B.ι),0≤(B.central k).re

def LowResidualNonnegative : Prop :=
  ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive→χ≠1→
    ∀ T : ℝ,∀ hT : 0<T,0≤(NaturalLowReduction.residual χ T hT).re

def ShortResidualNonnegative : Prop :=
  ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive→χ≠1→
    ∀ T Δ : ℝ,∀ hΔ : 1≤Δ,∀ hT : Δ^2≤T,0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re

theorem central_nonnegative (hs : EvenNonzeroSign) : CentralNonnegative := by
  intro q _ hq χ hp B
  exact ActualCentralSignReduction.basis_nonnegative hp B (hs q hq χ hp B)

end DirichletWeylBound.CubeFreeMomentSigns
