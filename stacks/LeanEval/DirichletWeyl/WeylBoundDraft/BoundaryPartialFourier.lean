module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryPartialFourier

open Complex

/-- The actual normalized horizontal Fourier coefficient, with its negative additive phase. -/
noncomputable def value (q : ℕ) [NeZero q] (K : ZMod q → ZMod q → ℂ) (c k : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ d : ZMod q, K c d * ZMod.stdAddChar (-(k*d))

end DirichletWeylBound.BoundaryPartialFourier
