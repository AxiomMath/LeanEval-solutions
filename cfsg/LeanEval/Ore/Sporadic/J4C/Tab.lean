module

public import LeanEval.Ore.Sporadic.J4C.TabData
public import LeanEval.Ore.Sporadic.J4C.Bridge4
public import LeanEval.Ore.Sporadic.CertKitBig.Trees

/-!
# J4-3A: letter and tree tables, accessors, the checks (as `Bool`)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.LeanEval.Ore.CertKitBig

@[expose] def letT (l p : Nat) : Nat := ap11 (LETS.getD l 0) p
@[expose] def letV (l p : Nat) : Nat := ap11 (LETIS.getD l 0) p
@[expose] def cntN (i : Nat) : Nat := CNTS.getD i 0
@[expose] def parN (i k : Nat) : Nat := ap11 (PARS.getD i 0) k
@[expose] def labN (i k : Nat) : Nat := ap11 (LABS.getD i 0) k
@[expose] def posN (i q : Nat) : Nat := ap11 (POSS.getD i 0) q
@[expose] def baseN (i k j : Nat) : Nat := ((BIS.getD i 0) >>> (33 * k + 11 * j)) % 2048

/-- generator tables: `c1, c1⁻¹, c2, c2⁻¹` -/
@[expose] def genT (a p : Nat) : Nat :=
  if a = 0 then ap11 F1 p else if a = 1 then ap11 F1i p else if a = 2 then ap11 F2 p else ap11 F2i p

/-- evaluate a word (`a * b * ...`, rightmost applied first) -/
@[expose] def evalW (w : List Nat) (p : Nat) : Nat := w.foldr (fun a q => genT a q) p

/-- the tree data -/
@[expose] def tdat : TreeData 1980 3 where
  nl := 20
  Lt := letT
  Li := letV
  cnt := cntN
  par := parN
  lab := labN

@[expose] def lettersOK : Bool :=
  (List.range 20).all fun l =>
    tabOK (LETS.getD l 0) (LETIS.getD l 0) && tabOK (LETIS.getD l 0) (LETS.getD l 0) &&
    (List.range 1980).all fun p => letT l p == evalW (LWORDS.getD l []) p

@[expose] def shapeOK : Bool :=
  (List.range 3).all fun i => (List.range (cntN i)).all fun k =>
    k == 0 || (parN i k < k && labN i k < 20)

@[expose] def fixOK : Bool :=
  (List.range 3).all fun i => (List.range (cntN i)).all fun k =>
    (List.range i).all fun j => tdat.tev i k j == j

@[expose] def posOK : Bool :=
  (List.range 3).all fun i => (List.range (cntN i)).all fun k =>
    posN i (tdat.tev i k i) == k

@[expose] def baseOK : Bool :=
  (List.range 3).all fun i => (List.range (cntN i)).all fun k =>
    (List.range 3).all fun j => baseN i k j == tdat.tev i k j

end CFSG.LeanEval.Ore.J4C
