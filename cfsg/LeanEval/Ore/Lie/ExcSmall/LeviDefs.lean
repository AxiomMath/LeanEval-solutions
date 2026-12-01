module

public import CFSG.LieType.Chevalley.ParabolicRadicalLevi
public import CFSG.LieType.Chevalley.ParabolicGradedAction

/-! Definitions for `LeviFactor`: lower Levi unipotent group and the type-A predicate. -/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Lower unipotent part of the standard Levi. -/
@[expose] def negLeviUnipotent (τ : Tag) (K : Type) [Field K] (J : Set (Fin τ.rank)) :
    Subgroup (ModGL τ K) :=
  rootSpan τ K {α | IsRoot τ α ∧ -α ∈ parabolicPosRoots τ J}

end CFSG.LeanEval.Ore.ExcSmall
