module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Zeta
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.ClassNumberBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.ClassNumberPoly
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.LieCase
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.OuterPolylog
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Main

/-!
# T1 from the classification, outer route

, `CollisionBounded` and `LieLargeFieldCase` from the classification, via the
weak Landazuri–Seitz bound, polynomial class numbers and polylogarithmic outer automorphism groups.

Blueprint node: the "Outer route" assembly (`Lie-L`, `LCN`) in `BLUEPRINT.md`.
Main results: the classification-based inputs for `CollisionBounded` and `LieLargeFieldCase`.
References: Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037) (Lie type case); Landazuri–Seitz, Liebeck–Shalev, Fulman–Guralnick for the
representation degree and class number inputs.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- `LieClassNumberBound` (outer route). -/
theorem lieClassNumberBound_of_classification' : LieClassNumberBound.{u} :=
  lieClassNumberBound_of_poly lieQuasirandomWeak lieClassNumberPoly

/-- **Uniformly bounded `ζ_S(4D-2)`** for finite quasisimple groups, from the classification. -/
theorem collisionBounded_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    CollisionBounded.{u} :=
  collisionBounded_of_lieClassNumberBound hCFSG lieClassNumberBound_of_classification'

/-- **NS12 §§4.1.4–4.1.6** for groups of Lie type over large fields (outer route). -/
theorem lieLargeFieldCase_of_classification' (hCFSG : TauCeti.ClassificationStatement.{u}) :
    LieLargeFieldCase.{u} :=
  lieLargeFieldCase_of_outer (collisionBounded_of_classification hCFSG) lieQuasirandomWeak
    lieOuterPolylog

end NikolovSegal.KeyThm.T1
