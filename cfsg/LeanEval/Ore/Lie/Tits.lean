module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Basic
import LeanEval.Ore.Lie.Tits.Reduction
public import CFSG.HardMathSupport.Cooperstein.Coordinator.FFExclusionsTwo
public import CFSG.Sporadic.Schreier.TitsOuter

/-!
# Ore's conjecture for the Tits group

Entry point for the Lie-type index `tits` on the TauCeti candidate carrier.  The reduction to
the concrete group is `Tits.Reduction`; the commutator property is checked by kernel-checkable
certificates (see the `Tits.*` data and certificate modules).
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Ore's conjecture for the Lie-type family `tits`, on the TauCeti candidate carrier. -/
theorem ore_lie_tits (hv : (.tits : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.tits, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.tits, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.tits, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.tits, hv⟩) = Set.univ := by
  have h := CFSG.HardMathSupport.Cooperstein.Coordinator.reeTitsModel_tits_of_lie hv
    (MulEquiv.refl (CFSGIndex.lie ⟨.tits, hv⟩).Group)
  obtain ⟨e⟩ := CFSG.Sporadic.Schreier.Tits.titsModelEquiv _ 2 1 h
  exact commutatorSet_eq_univ_of_mulEquiv e (Set.eq_univ_of_forall Tits.titsD_good)

end CFSG.LeanEval.Ore
