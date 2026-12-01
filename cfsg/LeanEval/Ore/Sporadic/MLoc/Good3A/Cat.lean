module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.CatComm
public import LeanEval.Ore.Sporadic.MLoc.Good3A.CatCent
public import LeanEval.Ore.Sporadic.MLoc.Good3A.CatRoot
public import LeanEval.Ore.Sporadic.Fi24D.InvolClass

/-!
# Good3A: generic category lemmas (see `BLUEPRINT-Good3A.md`, Route 2)

Each lemma produces `LiftDataCoset gmat_eq_griess S3 (rep i)` for a Fi24′ class `rep i` from a
structural property of the class. The leaves live in `CatTwoB`, `CatComm`, `CatCent`, `CatRoot`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D

/-- **`isConj_rep2_of_fix`** (placeholder for the Fi24′, `Fi24D/InvolClass`): an involution
with 504 fixed points on the 306936 points is conjugate to the 2b-representative `rep 2`.
Now `Fi24D.isConj_rep2_of_fix`. -/
theorem isConj_rep2_of_fix' (w : CFSG.Sporadic.Fi24.J) (hw : orderOf w = 2)
    (hfix : Nat.card {x : Fin 306936 // w • x = x} = 504) : IsConj (rep 2) w :=
  Fi24D.isConj_rep2_of_fix w hw hfix

end CFSG.LeanEval.Ore.M
