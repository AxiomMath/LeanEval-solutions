module

public import CFSG.Blueprint.NativeSporadic
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.HND.Assembly

/-!
# HN, Ore: transfer to the native carrier

Transports `commutatorSet PH = univ` (permutation model of `HN`, Schreier–Sims data) to the native carrier `HN` along the isomorphism `hnEquivP`. Route: class-by-class certificate; reference: ATLAS of Finite Groups.
-/

public section

namespace CFSG.LeanEval.Ore.HND

set_option maxRecDepth 20000

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.HNSchreier in
/-- transfer from the permutation model `PH` to the native carrier `HN` -/
theorem commutatorSet_HN : commutatorSet HN = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv (hnEquivP : HN ≃* PH) commutatorSet_PH

end CFSG.LeanEval.Ore.HND
