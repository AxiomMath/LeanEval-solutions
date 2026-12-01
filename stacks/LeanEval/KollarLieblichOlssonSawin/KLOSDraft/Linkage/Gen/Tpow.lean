module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjSectionsUniqueness

set_option maxSynthPendingDepth 3

/-!
# `tpow X L m ≅ tensorPowModule X L m` (bridge between the two tensor power constructions)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Gen

variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

instance : Stacks.Ample.IsInvertibleModule X L :=
  inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)

/-- The isomorphism between the `m`-th tensor power `KLOS.tpow X L m` of an invertible module and Stacks' `tensorPowModule X L m` (for `m : ℕ` cast to `ℤ`). -/
def tpowIso (m : ℕ) : KLOS.tpow X L m ≅ Stacks.Ample.tensorPowModule X L (m : ℤ) :=
  Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (m : ℤ)

/-- Transport of a restriction relation along an isomorphism of modules. -/
theorem relation_transport {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (g : Γ(X, U))
    (x y : Γ(M, ⊤))
    (h : g • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op y) :
    g • N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ x) =
      N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ y) := by
  rw [Stacks.AlgebraicGeometry.ProjSectionsUnique.map_app e.hom le_top x,
    Stacks.AlgebraicGeometry.ProjSectionsUnique.map_app e.hom le_top y,
    ← Scheme.Modules.Hom.app_smul, h]

end KLOS.Gen

end
