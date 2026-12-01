module

public import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder

set_option maxSynthPendingDepth 3

/-!
# Algebraic Hartogs for nonnegative order (helper for `Hartogs.lean`)

Variant of `Stacks.AlgebraicGeometry.UnitsNormalProper.exists_section_of_forall_ord_eq_zero`
with the hypothesis `ord = 0` weakened to `0 ≤ ord`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order
open Stacks.AlgebraicGeometry.UnitsNormalProper

universe u

namespace KLOS.Lsim

/-- At a codimension-one point of a normal integral locally Noetherian scheme, an element of the
function field of nonnegative order of vanishing is the image of an element of the local ring. -/
theorem hartogs_exists_algebraMap_of_ord_nonneg {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsNormal X] {x : X} (hx : coheight x = 1)
    {z : X.functionField} (hz : z ≠ 0) (h0 : 0 ≤ Scheme.ord z x) :
    ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = z := by
  have hdvr := isDiscreteValuationRing_stalk (X := X) hx
  have hle : Multiplicative.ofAdd (0 : ℤ) ≤ Scheme.ordHom x hx z :=
    (Scheme.le_ord_iff hx hz).mp h0
  have hfrac : 1 ≤ Ring.ordFrac (X.presheaf.stalk x) z := by
    have : Scheme.ordHom x hx = Ring.ordFrac (X.presheaf.stalk x) := rfl
    rw [← this]; simpa using hle
  refine IsDiscreteValuationRing.exists_lift_of_le_one ?_
  rw [Ring.ordFrac_eq_valuation_inv] at hfrac
  have hv : (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation
      X.functionField z ≠ 0 := by simpa using hz
  exact (one_le_inv₀ (zero_lt_iff.mpr hv)).mp hfrac

/-- **Algebraic Hartogs on an affine open, nonnegative-order form.** -/
theorem hartogs_exists_section_of_forall_ord_nonneg {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsNormal X] (U : X.affineOpens) [Nonempty U.1]
    {z : X.functionField} (hz : z ≠ 0)
    (h0 : ∀ y : X, y ∈ U.1 → coheight y = 1 → 0 ≤ Scheme.ord z y) :
    ∃ r : Γ(X, U.1), algebraMap Γ(X, U.1) X.functionField r = z := by
  have hU : IsAffineOpen U.1 := U.2
  have : IsDomain Γ(X, U.1) := AlgebraicGeometry.IsIntegral.component_integral U.1
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsIntegrallyClosed Γ(X, U.1) :=
    (AlgebraicGeometry.isNormal_iff_forall_affineOpen_normal X).mp inferInstance U inferInstance
  have : IsFractionRing Γ(X, U.1) X.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U.1 hU
  refine exists_algebraMap_eq_of_forall_height_eq_one X.functionField fun q hq => ?_
  let q' : ↥(Spec Γ(X, U.1)) := q
  have hround : hU.isoSpec.hom.base (hU.isoSpec.inv.base q') = q := by
    rw [← Scheme.Hom.comp_apply, hU.isoSpec.inv_hom_id]
    rfl
  obtain ⟨u, hpq⟩ : ∃ u : U.1, hU.primeIdealOf u = q := ⟨hU.isoSpec.inv.base q', hround⟩
  have hch : coheight (u : X) = 1 := by
    rw [show (u : X) = U.1.ι.base u from rfl,
      AlgebraicGeometry.coheight_eq_of_isOpenImmersion U.1.ι (x := u),
      ← AlgebraicGeometry.coheight_eq_of_isOpenImmersion hU.isoSpec.hom (x := u),
      ← AlgebraicGeometry.idealHeight_eq_coheight, show hU.isoSpec.hom.base u = q from hpq]
    exact hq
  obtain ⟨a, hae⟩ := hartogs_exists_algebraMap_of_ord_nonneg hch hz (h0 _ u.2 hch)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (u : X)) q.asIdeal := by
    rw [← hpq]; exact hU.isLocalization_stalk u
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl a
  refine ⟨b, s.1, s.2, ?_⟩
  have hbs' : IsLocalization.mk' (X.presheaf.stalk (u : X)) b s = a := hbs
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk (u : X)) b s
  rw [hbs'] at hspec
  have hcg := congrArg (algebraMap (X.presheaf.stalk (u : X)) X.functionField) hspec
  rw [map_mul, hae] at hcg
  rwa [IsScalarTower.algebraMap_apply Γ(X, U.1) (X.presheaf.stalk (u : X)) X.functionField s.1,
    IsScalarTower.algebraMap_apply Γ(X, U.1) (X.presheaf.stalk (u : X)) X.functionField b]

end KLOS.Lsim

end
