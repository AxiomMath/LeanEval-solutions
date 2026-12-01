module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.Suz.Main

/-! # Ore's conjecture for Suz

Every element of the sporadic group Suz (in its native carrier `Carrier .Suz`) is a commutator. Route: transport to the 12-dimensional matrix model `Gp`, where the generic certificate framework `ore_of_certs` is fed with the kernel-checked data of `Suz.CheckAll`. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Suz`, in its native carrier. -/
theorem ore_sporadic_Suz [Finite (Carrier .Suz)] [IsSimpleGroup (Carrier .Suz)]
    (hnc : ¬ IsMulCommutative (Carrier .Suz)) :
    commutatorSet (Carrier .Suz) = Set.univ :=
  SuzS.ore_Carrier_Suz

end CFSG.LeanEval.Ore
