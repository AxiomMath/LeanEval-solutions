import Mathlib.Basic.Finite.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

theorem ore_conjecture (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) (hCFSG : TauCeti.ClassificationStatement.{0}) :
    commutatorSet G = Set.univ := by
  sorry
