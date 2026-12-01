module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.ClassPartitionTh
import LeanEval.Ore.Sporadic.Th.ClassData

/-!
# Ore's conjecture for the sporadic group `Th`

Public entry point: `ore_sporadic_Th`; the Thompson group `Th` is shown to have every element a commutator by a class-by-class certificate (`ThD`, `ThM`). Reference: the ATLAS of Finite Groups.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Th`, in its native carrier. -/
theorem ore_sporadic_Th [Finite (Carrier .Th)] [IsSimpleGroup (Carrier .Th)]
    (hnc : ¬ IsMulCommutative (Carrier .Th)) :
    commutatorSet (Carrier .Th) = Set.univ := by
  obtain ⟨n, r, c, h1, h2, h3, h4⟩ := Th_class_data
  exact commutatorSet_eq_univ_of_classes_Th Finset.univ r c (fun i _ => h1 i) (fun i _ => h2 i)
    (fun i _ j _ hij => h3 i j hij) (by simpa using h4)

end CFSG.LeanEval.Ore
