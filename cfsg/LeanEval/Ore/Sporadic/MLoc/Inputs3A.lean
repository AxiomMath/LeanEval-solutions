module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd31
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd54
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd69
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd73
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd74
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd83
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd84
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd85
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd87
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd88
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd91
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd92
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd93
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd98
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd99
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd100
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd101
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd105
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd106

/-!
# Weak 3A input of the `ore_sporadic_M` assembly
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated

/-- H-3A (weak form). Every element `g` of `C(3A) = 3.Fi24'` with `t3A ∈ ⟨g⟩` and no commuting
involution is a commutator in `M`; obtainable from `ThreeAWit.Final.local3A_gmat'`. -/
theorem M_local_3A' : ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
    NoInvol g → g ∈ commutatorSet Gmat := by
  refine local3A_of_oddData ?_
  intro i hi
  simp only [oddClasses, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oddData_31
  · exact oddData_54
  · exact oddData_57
  · exact oddData_69
  · exact oddData_73
  · exact oddData_74
  · exact oddData_83
  · exact oddData_84
  · exact oddData_85
  · exact oddData_87
  · exact oddData_88
  · exact oddData_91
  · exact oddData_92
  · exact oddData_93
  · exact oddData_98
  · exact oddData_99
  · exact oddData_100
  · exact oddData_101
  · exact oddData_105
  · exact oddData_106

end CFSG.LeanEval.Ore.M
