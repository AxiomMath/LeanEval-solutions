module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic

set_option maxSynthPendingDepth 3

/-!
# The restriction of `V_m(P)` to a closed integral subscheme `D` (uniform Bertini step)

For `D` a closed subset of `X` we write `Dred D` for its reduced ideal sheaf, `Yof D` for the
reduced closed subscheme with its closed immersion `ιY D : Yof D ⟶ X` and structure morphism
`gY = ιY ≫ f`. The restriction map sends the sections of `L^m` vanishing on `closure P` to sections
of the pullback `(ιY)^* L^m` on `Y`; the image is a linear system `VY` on `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- The reduced ideal sheaf of the support of `D`. -/
abbrev Dred (D : X.IdealSheafData) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal D.support

/-- The reduced closed subscheme on the support of `D`. -/
abbrev Yof (D : X.IdealSheafData) : Scheme.{u} := (Dred D).subscheme

/-- The closed immersion `Yof D ⟶ X`. -/
abbrev ιY (D : X.IdealSheafData) : Yof D ⟶ X := (Dred D).subschemeι

/-- The structure morphism `Yof D ⟶ Spec k`. -/
abbrev gY (D : X.IdealSheafData) : Yof D ⟶ Spec (.of k) := ιY D ≫ f

/-- The pullback of `L^m` to `Y`. -/
abbrev LY (D : X.IdealSheafData) (m : ℤ) : (Yof D).Modules :=
  (Scheme.Modules.pullback (ιY D)).obj (tensorPowModule X L m)

/-- `V_m(P)`: sections of `L^m` vanishing on `closure P`. -/
abbrev VS (P : Set X) (m : ℤ) :
    Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L m)) :=
  vanishingSections k f (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m

/-- The restriction of `V_m(P)` to `Y`, as a `k`-linear map. -/
def resY (D : X.IdealSheafData) (P : Set X) (m : ℤ) :
    VS f L P m →ₗ[k] Stacks.Bertini.globalSections k (gY f D) (LY L D m) :=
  (restrictionMap k f (Dred D) (tensorPowModule X L m)).comp (VS f L P m).subtype

/-- The linear system `V_Y`: the image of `V_m(P)` on `Y`. -/
def VY (D : X.IdealSheafData) (P : Set X) (m : ℤ) : LinSys (gY f D) (LY L D m) :=
  LinearMap.range (resY f L D P m)

end KLOS.Bertini.Step

end
