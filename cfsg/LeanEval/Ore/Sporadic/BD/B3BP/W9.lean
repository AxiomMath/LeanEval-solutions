module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.B3B.H4Cert

/-!
# B-3B: piece `W9` for `D0`

Instantiates the abstract `H4.W9` at the explicit data `D0`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

/-- B-3B piece `W9Stmt` for the data `D0` (`BD/B3BP/Conj.lean`) -/
theorem W9_D0 : W9Stmt D0 := ⟨B3B.H4.W9 D0⟩

end CFSG.LeanEval.Ore.BD.B3B
