module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.Skeleton

/-! # TwoGen: finite (presented) leaves -/

public section

namespace NikolovSegal.TwoGen

open TauCeti

theorem genBy_sporadic_proof : ∃ c : ℕ, ∀ s : SporadicName, GenBy c s.Group := by
  refine ⟨Finset.univ.sup fun s : SporadicName => s.presentation.generatorCount, fun s => ?_⟩
  have hle : s.presentation.generatorCount ≤
      Finset.univ.sup fun s : SporadicName => s.presentation.generatorCount :=
    Finset.le_sup (f := fun s : SporadicName => s.presentation.generatorCount) (Finset.mem_univ s)
  refine GenBy.mono hle ?_
  refine ⟨fun i => PresentedGroup.of i, ?_⟩
  unfold SporadicName.Group
  exact PresentedGroup.closure_range_of _

end NikolovSegal.TwoGen
