module

public import LeanEval.Ore.Sporadic.B5B.Defs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WitPart
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Wit78

/-!
# B5B-3: assembly of the `Gmat`-level commutator `Witness` from the per-class witnesses
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.LeanEval.Ore.M.C5B.Gmat

set_option maxRecDepth 100000

/-- **Witness** from the 12·4 per-class witnesses (`k = 7, 8` open, see `Gmat/Wit78.lean`). -/
theorem witness_of_parts : Witness := by
  intro k hk1 hk2 j hj1 hj2
  interval_cases k
  · interval_cases j
    · exact wit_1_1
    · exact wit_1_2
    · exact wit_1_3
    · exact wit_1_4
  · interval_cases j
    · exact wit_2_1
    · exact wit_2_2
    · exact wit_2_3
    · exact wit_2_4
  · interval_cases j
    · exact wit_3_1
    · exact wit_3_2
    · exact wit_3_3
    · exact wit_3_4
  · interval_cases j
    · exact wit_4_1
    · exact wit_4_2
    · exact wit_4_3
    · exact wit_4_4
  · interval_cases j
    · exact wit_5_1
    · exact wit_5_2
    · exact wit_5_3
    · exact wit_5_4
  · interval_cases j
    · exact wit_6_1
    · exact wit_6_2
    · exact wit_6_3
    · exact wit_6_4
  · interval_cases j
    · exact wit_7 1 (by omega) (by omega)
    · exact wit_7 2 (by omega) (by omega)
    · exact wit_7 3 (by omega) (by omega)
    · exact wit_7 4 (by omega) (by omega)
  · interval_cases j
    · exact wit_8 1 (by omega) (by omega)
    · exact wit_8 2 (by omega) (by omega)
    · exact wit_8 3 (by omega) (by omega)
    · exact wit_8 4 (by omega) (by omega)
  · interval_cases j
    · exact wit_9_1
    · exact wit_9_2
    · exact wit_9_3
    · exact wit_9_4
  · interval_cases j
    · exact wit_10_1
    · exact wit_10_2
    · exact wit_10_3
    · exact wit_10_4
  · interval_cases j
    · exact wit_11_1
    · exact wit_11_2
    · exact wit_11_3
    · exact wit_11_4
  · interval_cases j
    · exact wit_12_1
    · exact wit_12_2
    · exact wit_12_3
    · exact wit_12_4

end CFSG.LeanEval.Ore.M.C5B.B5B
