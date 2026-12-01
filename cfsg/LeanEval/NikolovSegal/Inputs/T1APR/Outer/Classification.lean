module

public import LeanEval.NikolovSegal.Inputs.T1APR.Zeta
public import LeanEval.NikolovSegal.Inputs.T1APR.Outer.ClassNumberBound
public import LeanEval.NikolovSegal.Inputs.T1APR.Outer.ClassNumberPoly
public import LeanEval.NikolovSegal.Inputs.T1APR.Outer.LieCase
public import LeanEval.NikolovSegal.Inputs.T1APR.Outer.OuterPolylog
public import LeanEval.NikolovSegal.Inputs.T1APR.LS.Main

/-!
# T1 from the classification, outer route

, `CollisionBounded` and `LieLargeFieldCase` from the classification, via the
weak Landazuri–Seitz bound, polynomial class numbers and polylogarithmic outer automorphism groups.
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
