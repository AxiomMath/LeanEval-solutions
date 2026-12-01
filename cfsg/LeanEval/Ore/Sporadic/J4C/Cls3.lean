module

public import LeanEval.Ore.Sporadic.J4C.Cls2

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

/-- commutator witness check on the base points (non-special classes) -/
@[expose] def commChk (kk : Nat) : Bool :=
  decide (NV (XSL.getD kk (0, 0, 0))) && decide (NV (YSL.getD kk (0, 0, 0))) &&
  (List.range 3).all fun j =>
    nfEv (XSL.getD kk (0, 0, 0)) (nfEv (YSL.getD kk (0, 0, 0))
      (nfEvI (XSL.getD kk (0, 0, 0)) (nfEvI (YSL.getD kk (0, 0, 0)) j))) == ap11 (clsT kk) j

/-- special classes: the word check on the base points -/
@[expose] def wordChk (kk : Nat) (w : List Nat) : Bool :=
  (List.range 3).all fun j => evalW w j == ap11 (clsT kk) j

/-- the words of the two special classes (class ids 5 and 6) -/
@[expose] def wSp6 : List Nat := (List.range 7).flatMap fun _ => [0, 2, 2]
@[expose] def wSp5 : List Nat := (List.range 7).flatMap fun _ => [3, 3, 1]

/-- full per-class check (class `kk`; special classes are `kk = 4, 5`) -/
@[expose] def clsChk (kk : Nat) : Bool :=
  baseChk kk && (if kk = 4 then wordChk kk wSp5 else if kk = 5 then wordChk kk wSp6 else commChk kk)

end CFSG.LeanEval.Ore.J4C
