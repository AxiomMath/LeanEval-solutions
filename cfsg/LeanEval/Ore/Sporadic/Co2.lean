module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.ClassCover
import LeanEval.Ore.Sporadic.Co2.ClassData

/-! # Ore's conjecture for Co₂

Every element of the sporadic group Co₂ (in its native carrier `Carrier .Co2`) is a commutator. Route: class-cover criterion `commutatorSet_eq_univ_of_class_cover`: commutator class representatives with centraliser bounds whose class sizes sum to `|Co₂|` (data of `Co2.ClassData`). Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Co2`, in its native carrier. -/
theorem ore_sporadic_Co2 [Finite (Carrier .Co2)] [IsSimpleGroup (Carrier .Co2)]
    (hnc : ¬ IsMulCommutative (Carrier .Co2)) :
    commutatorSet (Carrier .Co2) = Set.univ := by
  obtain ⟨r, c, hc, hcent, hne, hsum, hcomm⟩ := co2_class_data hnc
  refine commutatorSet_eq_univ_of_class_cover r c hc hcent hne ?_ hcomm
  rw [co2_card hnc]; exact hsum

end CFSG.LeanEval.Ore
