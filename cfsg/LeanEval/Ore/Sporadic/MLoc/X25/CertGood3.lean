module

public import LeanEval.Ore.Sporadic.MLoc.X25.CertCheck

/-!
# X25, Step C: data conditions, part 3 (`17 ≤ i < 25`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open scoped Matrix

theorem good_3 : ∀ i < 25, 17 ≤ i → goodAux (T5.Lat5 i) (CD.QL.getD i []) (CD.EL.getD i []) (CD.DL.getD i [])
    (CD.ABL.getD i (0, 0)).1 (CD.ABL.getD i (0, 0)).2 (CD.Cands.getD i []) := by
  decide +kernel

end X25

end CFSG.LeanEval.Ore.M.C5B
