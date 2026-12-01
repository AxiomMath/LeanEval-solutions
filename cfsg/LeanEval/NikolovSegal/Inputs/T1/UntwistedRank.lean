module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Untwisted rank of a Lie-type index

`untwistedRank d` is the Lie rank of the untwisted group underlying `d` (`1` for Suzuki/Ree/Tits).
-/

public section

namespace NikolovSegal.T1

open TauCeti in
/-- Lie rank of the (untwisted) group underlying a Lie-type index; `1` for Suzuki/Ree/Tits. -/
@[expose] def untwistedRank : LieTypeIndex → ℕ
  | .A r _ | .twistedA r _ | .B r _ | .C r _ | .D r _ | .twistedD r _ => r
  | .E6 _ | .twistedE6 _ => 6
  | .E7 _ => 7
  | .E8 _ => 8
  | .F4 _ | .trialityD4 _ => 4
  | .G2 _ => 2
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1

end NikolovSegal.T1
