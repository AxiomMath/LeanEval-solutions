module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeHolds

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Smooth base change for abelian sheaves, without `Weil.Sites.EtaleComparison`

`Weil.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional` cannot be imported
together with `StacksFrontier...BoundedSmallEtaleSiteComparison` (both define
`AlgebraicGeometry.SmallEtale.sheafEquivFunctorCompSheafFiberIso`), so we restate the one
consequence we need from the `StacksFrontier` theorem (same proof as in Weil).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

/-- Smooth base change along a quasi-compact quasi-separated morphism (Stacks 0EYU), stated
directly from the `StacksFrontier` theorem: `Weil`'s version of this statement cannot be imported
together with `BoundedSmallEtaleSiteComparison` (both define `sheafEquivFunctorCompSheafFiberIso`). -/
theorem isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth
    {X T S XT : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (f' : XT ⟶ T) (g' : XT ⟶ X)
    (sq : IsPullback f' g' g f) [QuasiCompact f] [QuasiSeparated f] [Smooth g]
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) (hF : HasTorsionOrdersInvertibleOn S F)
    (i : ℕ) : IsIso ((higherBaseChangeMapAb g f f' g' sq.w i).app F) :=
  SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth g f' g' f sq F
    (fun t a ↦ hF.exists_nsmul_eq_zero_smallEtaleStalkAb t a) i

end ChowlaDraft
