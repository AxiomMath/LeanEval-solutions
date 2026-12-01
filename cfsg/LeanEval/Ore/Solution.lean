module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
import Comparator.Solution
import LeanEval.Ore.Reduction

/-! `Solution.lean` is a `module` so that it loads only the public (statement) closure of the
reduction: a non-`module` file loads the full private data of all ~50 000 certificate modules. -/

public section

theorem ore_conjecture (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) :
    commutatorSet G = Set.univ := by
  exact CFSG.LeanEval.Ore.ore_conjecture_of_classification CFSGComparator.classification G hG
