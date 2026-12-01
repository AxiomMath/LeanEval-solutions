module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.KStrEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish

set_option maxSynthPendingDepth 3

/-!
# Translating `V ⊆ L κ E` into the linear system `V' ⊆ Γ(X, M)`

`V' = eLin '' V`.  Mobility and `ImageDimGE 2` of `V'` follow from `RatioTrdeg V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The linear system `V' = e(V) ⊆ Γ(X, M)`. -/
def Vmap {E : Div X} [Algebra k X.functionField] {S : KStr X k} (Mo : SheafModel S E)
    (V : Submodule k (L k E)) : Bertini.LinSys S.g Mo.M :=
  V.map Mo.eLin.toLinearMap


end KLOS.HP647.Leaf

end
