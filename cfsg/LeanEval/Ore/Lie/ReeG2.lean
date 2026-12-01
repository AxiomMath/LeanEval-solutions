module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import CFSG.Adapters.TauCetiExceptional.ReeBridge
import LeanEval.Ore.Basic
import LeanEval.Ore.Lie.ReeG2.Transfer
import LeanEval.Ore.Lie.ReeG2.Core

/-!
# Ore's conjecture for the Ree groups `²G₂(3^(2m+1))`

The TauCeti carrier is identified (`reeG2Bridge`) with the Ree group over `GaloisField 3 (2m+1)`;
the derived central quotient `ore_derivedCentralQuotient_reeG2` (from `ReeG2.Transfer`) and the
Ree-group result `ore_reeGamma` (`ReeG2.Core`) then give the claim via
`commutatorSet_eq_univ_of_mulEquiv`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Ore's conjecture for the Lie-type family `reeG2`, on the TauCeti candidate carrier. -/
theorem ore_lie_reeG2 (m : ℕ) (hv : (.reeG2 m : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) = Set.univ := by
  have ha : 1 ≤ m := by
    have h := ((LieTypeIndex.valid_iff _).1 hv).1
    simpa [LieTypeIndex.inStandardRange_iff] using h
  have hK : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
    GaloisField.card 3 (2 * m + 1) (by omega)
  obtain ⟨φ⟩ := CFSG.TauCetiBridge.reeG2Bridge m hv (GaloisField 3 (2 * m + 1)) hK
  haveI : CharP (GaloisField 3 (2 * m + 1)) CFSG.LieType.Ree.ReeTag.G2.prime :=
    inferInstanceAs (CharP (GaloisField 3 (2 * m + 1)) 3)
  refine commutatorSet_eq_univ_of_mulEquiv φ.symm ?_
  exact ore_derivedCentralQuotient_reeG2 m ha _ hK (ore_reeGamma ha hK)

end CFSG.LeanEval.Ore
