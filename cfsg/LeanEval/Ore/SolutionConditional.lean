module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import LeanEval.Ore.Reduction

/-! A `module`, so that only the public closure of the reduction is loaded (see `Solution.lean`). -/

public section

theorem ore_conjecture (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) (hCFSG : TauCeti.ClassificationStatement.{0}) :
    commutatorSet G = Set.univ := by
  exact CFSG.LeanEval.Ore.ore_conjecture_of_classification hCFSG G hG
