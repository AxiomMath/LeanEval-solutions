module

public import LeanEval.Ore.Sporadic.J4C.TabLab
public import LeanEval.Ore.Sporadic.J4C.TabChain

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

/-- the label: orbital of the pair `(p,q)` -/
@[expose] def labM (p q : Nat) : Nat := ((LABB.getD (p / 16) 0) >>> (9900 * (p % 16) + 5 * q)) % 32

/-- invariance of the label under the table `F`, rows `a ≤ p < b` -/
@[expose] def labInv (F : Nat) (a b : Nat) : Bool :=
  (List.range' a (b - a)).all fun p => (List.range 1980).all fun q =>
    labM (ap11 F p) (ap11 F q) == labM p q

end CFSG.LeanEval.Ore.J4C
