module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ZeroIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

set_option maxSynthPendingDepth 3

/-!
# Bridge for `exists_integral_zeroScheme`: `tw A m` vs `tensorPowModule`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI.LeafA

variable {Y : Scheme.{u}} (A : Y.Modules)
  [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]

instance isInvertibleModule_of (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A] :
    Stacks.Ample.IsInvertibleModule Y A := inferInstance

/-- `tw A m ≅ A^{⊗ m}`. -/
def twIso (m : ℤ) : tw A m ≅ Stacks.Ample.tensorPowModule Y A m :=
  Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ _ ≪≫
    Stacks.PowerFamilyBridge.tensorPowerModuleIso Y A m

end KLOS.HI.LeafA

end
