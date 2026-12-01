module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlipOdd
public import LeanEval.Ore.Lie.ExcResidue.TwoAssembly
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# E6(3): the `A5` Levi path (node `α₂` removed)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue

/-- the `A5` path of `E6` (all nodes except `α₂`, index `1`) -/
@[expose] def nodeE6 : Fin 5 → Fin Tag.E6.rank := fun a =>
  ⟨(![0, 2, 3, 4, 5] : Fin 5 → ℕ) a, by revert a; decide⟩

theorem isPath_E6 : IsPath Tag.E6 5 nodeE6 := ⟨by decide, by decide, by decide⟩

theorem pathRootsOK_E6 : PathRootsOK Tag.E6 nodeE6 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem commConstBound_E6 : RootOps.commConstBound Tag.E6 = 1 := by decide

end CFSG.LeanEval.Ore.ExcResidue.E6Three
