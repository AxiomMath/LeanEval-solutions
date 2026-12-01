module

public import LeanEval.Ore.Sporadic.B3B.P2N

/-!
# B3B model: the closure check for one table entry (kernel-checked in chunks `P2clc0 … P2clc15`)
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

@[expose] def clOK (k : ℕ) : Bool := (List.range 4).all fun l =>
    Nat.blt (pnx k l) 8192 && decide (nmul (nOf (pcode k)) (PGN.getD l []) = nOf (pcode (pnx k l)))

end CFSG.LeanEval.Ore.B3B.H3a
