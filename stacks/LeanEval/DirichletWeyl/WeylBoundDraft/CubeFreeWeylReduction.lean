module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeLowMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeShortMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreeWeylReduction
open Complex CubeFreeMomentSigns

/-- The exact frozen Weyl target needs prime cancellation and the three actual spectral
signs only at cube-free levels. All quantitative broad PLUS/MINUS estimates are internal. -/
theorem corollary_of_signs {A : ℝ} (hA : 2≤A) (hp : PrimeFieldCharacterSumBound A)
    (hs : EvenNonzeroSign) (hL : LowResidualNonnegative) (hS : ShortResidualNonnegative)
    (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ,
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
      ‖χ.LFunction (1/2+I*t)‖≤C*q^(1/6+ε)*(1+|t|)^(1/6+ε) := by
  apply NaturalMomentConsumer.corollary_of_tested
    (CubeFreeLowMoment.low_test hA hp (central_nonnegative hs) hL)
    (CubeFreeShortMoment.short_test (central_nonnegative hs) ?_) ε hε
  exact NaturalShortCutoffReduction.signed_of_H 182
    (NaturalShortBroadReduction.original_of_broad 182 le_rfl
      (CubeFreeShortMoment.broad_of_prime_and_signs hA hp hS))

end DirichletWeylBound.CubeFreeWeylReduction
