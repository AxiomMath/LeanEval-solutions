module

public import LeanEval.Ore.Sporadic.Fi24D.Cent
public import LeanEval.Ore.Sporadic.Fi24D.NonConjAll
public import LeanEval.Ore.Sporadic.Fi24D.Comm
public import LeanEval.Ore.Sporadic.ClassPartition
public import LeanEval.Ore.Sporadic.Criteria
public import LeanEval.Ore.Basic
public import CFSG.Blueprint.NativeSporadic

/-!
# Fi24-D: Ore for `Fi24'` by the class partition over its 108 classes
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24

/-- Every element of the Fi24′ model group `J` is a commutator. -/
theorem ore_J : commutatorSet J = Set.univ := by
  refine commutatorSet_eq_univ_of_classes (G := J) rep cenT rep_comm rep_nonconj cent_le ?_
  rw [card_J]
  exact sum_ok

/-- Every element of the native Fi24′ group is a commutator. -/
theorem ore_native : commutatorSet CFSG.Blueprint.NativeSporadic.Fi24prime = Set.univ :=
  commutatorSet_eq_univ_of_surjective (fi24EquivJ.symm : J →* _) fi24EquivJ.symm.surjective ore_J

end CFSG.LeanEval.Ore.Fi24D
