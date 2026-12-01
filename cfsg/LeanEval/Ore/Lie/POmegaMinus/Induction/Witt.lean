module

public import LeanEval.Ore.Lie.POmegaMinus.Embed
public import LeanEval.Ore.Lie.POmegaMinus.Form

/-!
# Ω⁻ induction, sub-lemma W: Witt-type transitivity of `Ω⁻_{2m+4}` on hyperbolic pairs
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- underlying matrix of an element of `Ω⁻_{2m+2}` -/
@[expose] def gmat {m : ℕ} {K : Type} [Field K] {b c : K} (g : OmegaM m K b c) :
    Matrix (Idx m) (Idx m) K :=
  ((g : Matrix.GeneralLinearGroup (Idx m) K) : Matrix (Idx m) (Idx m) K)

/-- the standard hyperbolic pair spanning the new plane of `embedGL` -/
@[expose] def estd (m : ℕ) (K : Type) [Field K] : Idx (m + 1) → K := Pi.single (splitFun m (.inr 0)) 1
@[expose] def fstd (m : ℕ) (K : Type) [Field K] : Idx (m + 1) → K := Pi.single (splitFun m (.inr 1)) 1

end CFSG.LeanEval.Ore.OmegaMinus
