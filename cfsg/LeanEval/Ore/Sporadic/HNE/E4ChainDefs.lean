module

public import LeanEval.Ore.Sporadic.HNE.E4Defs
public import LeanEval.Ore.Sporadic.CertKitBig.Trees

set_option maxRecDepth 100000

/-!
# `C(2B)`: Schreier trees of the 1920-point model (definitions of the kernel checks)
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

@[expose] def cntT (i : ℕ) : ℕ := if i = 0 then 1920 else if i = 1 then 192 else 10

/-- the letter tables (`dg 11 LTab (l * 1920 + p)`) -/
@[expose] def Lt4 (LTab l p : ℕ) : ℕ := dg 11 LTab (l * 1920 + p)

@[expose] def treeD (LTab ParT LabT : ℕ) : TreeData 1920 3 where
  nl := 12
  Lt := Lt4 LTab
  Li := fun l p => Lt4 LTab (l ^^^ 1) p
  cnt := cntT
  par := fun i k => dg 11 ParT (i * 1920 + k)
  lab := fun i k => dg 4 LabT (i * 1920 + k)

/-- position of a point in the tree of level `i` -/
@[expose] def posF (PosT i y : ℕ) : ℕ := dg 11 PosT (i * 1920 + y)

/-- evaluation of a word of letters (leftmost letter acts last) -/
@[expose] def evL (LTab : ℕ) (L : List ℕ) (p : ℕ) : ℕ := L.foldr (fun a x => Lt4 LTab a x) p

/-- the letter tables are permutations, inverse in pairs `l, l ^^^ 1` -/
@[expose] def chkLet (LTab : ℕ) : Bool :=
  (List.range 12).all fun l => (List.range 1920).all fun p =>
    decide (Lt4 LTab l p < 1920) && (Lt4 LTab (l ^^^ 1) (Lt4 LTab l p) == p)

/-- letters `0, 2` are the generators, the others products of earlier letters -/
@[expose] def chkDef (LTab PT0 PT1 : ℕ) (LDef : List (List ℕ)) : Bool :=
  (List.range 6).all fun m =>
    (LDef.getD (2 * m) []).all (fun a => decide (a < 2 * m)) &&
    (List.range 1920).all fun p =>
      Lt4 LTab (2 * m) p ==
        (if m = 0 then dg 11 PT0 p else if m = 1 then dg 11 PT1 p
          else evL LTab (LDef.getD (2 * m) []) p)

@[expose] def chkShape (ParT LabT : ℕ) : Bool :=
  (List.range 3).all fun i => (List.range (cntT i)).all fun k =>
    decide (0 < k) → (decide (dg 11 ParT (i * 1920 + k) < k) && decide (dg 4 LabT (i * 1920 + k) < 12))

@[expose] def chkFix (LTab ParT LabT : ℕ) : Bool :=
  (List.range 3).all fun i => (List.range (cntT i)).all fun k => (List.range i).all fun j =>
    (treeD LTab ParT LabT).tev i k j == j

@[expose] def chkPos (LTab ParT LabT PosT : ℕ) : Bool :=
  (List.range 3).all fun i => (List.range (cntT i)).all fun k =>
    posF PosT i ((treeD LTab ParT LabT).tev i k i) == k

end CFSG.LeanEval.Ore.HNE
