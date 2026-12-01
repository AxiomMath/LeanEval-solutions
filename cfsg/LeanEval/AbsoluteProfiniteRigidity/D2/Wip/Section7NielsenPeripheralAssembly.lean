module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterRankTwoPeripheralReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RankTwoInvariantAssembly

@[expose] public section

/-! Final subgroup-index bridge from the three explicit classical word inputs. -/
namespace Submission.Section7NielsenPeripheralAssembly

open Submission.SisterRankTwoPeripheralReduction
open Submission.Section7RankTwoInvariantAssembly

theorem sisterRankTwoInvariantSubgroupFiniteIndex_of_word_inputs
    (hnielsen : NielsenBoundaryPreserving)
    (hperiodic : PeriodicConjugacyPeripheral)
    (hgenerate : NielsenCommutatorGenerates) :
    SisterRankTwoInvariantSubgroupFiniteIndex := by
  intro U he d hd g hmap
  obtain ⟨e⟩ := he
  have htop := invariant_subgroup_eq_top hnielsen hperiodic hgenerate U e.symm g d hd hmap
  rw [htop]
  infer_instance

end Submission.Section7NielsenPeripheralAssembly
