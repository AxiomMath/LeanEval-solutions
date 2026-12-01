module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologyWithSupportComparison

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Leray for small étale pushforward with acyclic inner map

For `g : X ⟶ Y`, `f : Y ⟶ Z` and an abelian étale sheaf `F` on `X` with `R^p g_* F = 0`
for `p > 0`, we get `R^q (g ≫ f)_* F ≅ R^q f_* (g_* F)`.
-/

@[expose] public section

universe u

open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

/-- **Leray for an acyclic inner map.** If `R^p g_* F = 0` for `p > 0`, then
`R^q (g ≫ f)_* F ≅ R^q f_* (g_* F)`. -/
theorem nonempty_rightDerived_pushforward_comp_iso_of_isZero {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Z) (F : Sheaf X.smallEtaleTopology Ab.{u + 1})
    (hF : ∀ p : ℕ, 0 < p → IsZero (((smallEtalePushforwardAb g).rightDerived p).obj F))
    (q : ℕ) :
    Nonempty (((smallEtalePushforwardAb (g ≫ f)).rightDerived q).obj F ≅
      ((smallEtalePushforwardAb f).rightDerived q).obj ((smallEtalePushforwardAb g).obj F)) :=
  haveI : (smallEtalePushforwardAb g).IsRightAdjoint := (smallEtaleAdjunctionAb g).isRightAdjoint
  haveI : PreservesFiniteLimits (smallEtalePushforwardAb g) := inferInstance
  ⟨(Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso (smallEtalePushforwardAbCompIso g f).symm q).app F ≪≫
    Stacks.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfObjAcyclic
      (smallEtalePushforwardAb g) (smallEtalePushforwardAb f) F hF q⟩

/-- Stalkwise version: it suffices that all stalks of `R^p g_* F` (`p > 0`) vanish at all
geometric points. -/
theorem nonempty_rightDerived_pushforward_comp_iso_of_isZero_stalk {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Z) (F : Sheaf X.smallEtaleTopology Ab.{u + 1})
    (hF : ∀ p : ℕ, 0 < p → ∀ y : GeometricPoint Y,
      IsZero ((smallEtaleStalkAb y.hom).obj (((smallEtalePushforwardAb g).rightDerived p).obj F)))
    (q : ℕ) :
    Nonempty (((smallEtalePushforwardAb (g ≫ f)).rightDerived q).obj F ≅
      ((smallEtalePushforwardAb f).rightDerived q).obj ((smallEtalePushforwardAb g).obj F)) := by
  refine nonempty_rightDerived_pushforward_comp_iso_of_isZero g f F (fun p hp => ?_) q
  set R := ((smallEtalePushforwardAb g).rightDerived p).obj F
  have : IsIso (0 : R ⟶ R) := by
    rw [isIso_iff_forall_isIso_smallEtaleStalkAb]
    intro y
    rw [Functor.map_zero]
    have := hF p hp y
    exact ⟨0, this.eq_of_src _ _, this.eq_of_src _ _⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : R ⟶ R)]
  exact zero_comp

end ChowlaDraft
