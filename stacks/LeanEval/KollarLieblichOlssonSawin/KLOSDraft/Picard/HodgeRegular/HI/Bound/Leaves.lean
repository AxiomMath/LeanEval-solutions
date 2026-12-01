module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Needs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Positivity
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for `bounded_h0_of_degree` (cluster `HI/Bound`)

Setting: `Y` an integral proper regular surface over a field `k` of characteristic `0`, `A` ample.
For a nonzero section `s` of an invertible `P`, `C = Z(s) = zeroSchemeOf s` is an effective
Cartier divisor with structure map `ι : C ⟶ Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

/-- The closed subscheme `Z(s)`. -/
abbrev zeroSub (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P] (s : Γ(P, ⊤)) : Scheme.{u} :=
  (Stacks.Divisors.zeroScheme Y P s).subscheme

/-- The inclusion `Z(s) ⟶ Y`. -/
abbrev zeroι (P : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P] (s : Γ(P, ⊤)) : zeroSub P s ⟶ Y :=
  (Stacks.Divisors.zeroScheme Y P s).subschemeι

instance isProper_zeroι [IsProper g] (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P] (s : Γ(P, ⊤)) :
    IsProper (zeroι P s ≫ g) := inferInstance

end KLOS.HI

end
