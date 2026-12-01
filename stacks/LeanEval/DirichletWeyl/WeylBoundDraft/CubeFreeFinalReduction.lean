module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeResidualSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeWeylReduction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreeFinalReduction
open Complex

/-- The exact immutable target follows from prime-field cancellation and genuine
central positivity. All original cube-free LOW/SHORT residual signs are proved internally. -/
theorem corollary {A : ℝ} (hA : 2≤A) (hp : PrimeFieldCharacterSumBound A)
    (hs : CubeFreeMomentSigns.EvenNonzeroSign) (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ,
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
      ‖χ.LFunction (1/2+I*t)‖≤C*q^(1/6+ε)*(1+|t|)^(1/6+ε) :=
  CubeFreeWeylReduction.corollary_of_signs hA hp hs
    CubeFreeResidualSigns.low CubeFreeResidualSigns.short ε hε

end DirichletWeylBound.CubeFreeFinalReduction
