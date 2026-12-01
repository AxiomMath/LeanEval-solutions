module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.BD.B3BP.HC
public import LeanEval.Ore.Sporadic.B3B.H4Cert

/-!
# B-3B: piece `W3` for `D0`

Instantiates the abstract `H4.W3` with the setup given by `hC_D0` and the lower bound on `|S|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

/-- B-3B piece `W3Stmt` for the data `D0` (`BD/B3BP/Conj.lean`) -/
theorem W3_D0 : W3Stmt D0 :=
  ⟨H4.W3 (Setup.mk' D0 hC_D0 S_card_ge).1⟩

end CFSG.LeanEval.Ore.BD.B3B
