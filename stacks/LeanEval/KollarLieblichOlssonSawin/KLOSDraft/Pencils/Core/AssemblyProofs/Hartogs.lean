module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local

set_option maxSynthPendingDepth 3

/-!
# Algebraic Hartogs for `ord ≥ 0`

Variant of `Stacks.AlgebraicGeometry.UnitsNormalProper.exists_globalSection_of_forall_ord_eq_zero`
(StacksDraft, AxiomMath/stacks-project): a rational function with nonnegative order of vanishing at
every codimension-one point of a normal integral locally Noetherian scheme is a global section.
The proof is copied from there, replacing the unit step by
`Stacks.BombieriStepanov.exists_algebraMap_eq_of_ord_nonneg`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Pcore

/-- **Algebraic Hartogs on an affine open.** On a normal integral locally Noetherian scheme, an
element of the function field whose order of vanishing is zero at every codimension-one point is
a section over every nonempty affine open. -/
theorem exists_section_of_forall_ord_nonneg {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsNormal X] (U : X.affineOpens) [Nonempty U.1]
    {z : X.functionField} (hz : z ≠ 0)
    (h0 : ∀ y : X, coheight y = 1 → 0 ≤ Scheme.ord z y) :
    ∃ r : Γ(X, U.1), algebraMap Γ(X, U.1) X.functionField r = z := by
  have hU : IsAffineOpen U.1 := U.2
  have : IsDomain Γ(X, U.1) := AlgebraicGeometry.IsIntegral.component_integral U.1
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsIntegrallyClosed Γ(X, U.1) :=
    (AlgebraicGeometry.isNormal_iff_forall_affineOpen_normal X).mp inferInstance U inferInstance
  have : IsFractionRing Γ(X, U.1) X.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U.1 hU
  refine Stacks.AlgebraicGeometry.UnitsNormalProper.exists_algebraMap_eq_of_forall_height_eq_one X.functionField fun q hq => ?_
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
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk (X := X) hch
  obtain ⟨a, hae⟩ := Stacks.BombieriStepanov.exists_algebraMap_eq_of_ord_nonneg hch (h0 _ hch)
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

/-- **Algebraic Hartogs.** On a normal integral locally Noetherian scheme, an element of the
function field whose order of vanishing is zero at every codimension-one point is the image of a
global section. -/
theorem exists_globalSection_of_forall_ord_nonneg {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsNormal X] {z : X.functionField} (hz : z ≠ 0)
    (h0 : ∀ y : X, coheight y = 1 → 0 ≤ Scheme.ord z y) :
    ∃ a : Γ(X, ⊤), X.presheaf.germ ⊤ (genericPoint X) trivial a = z := by
  classical
  have hgen (V : X.Opens) (hV : Nonempty V) : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have hpick : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 := fun x => by
    obtain ⟨V, hV, hxV, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (x := x) (U := ⊤) trivial
    exact ⟨⟨V, hV⟩, hxV⟩
  choose V hxV using hpick
  have hne (x : X) : Nonempty ((V x).1) := ⟨⟨x, hxV x⟩⟩
  have hsec : ∀ x : X, ∃ r : Γ(X, (V x).1), X.germToFunctionField (V x).1 r = z := fun x =>
    have := hne x
    exists_section_of_forall_ord_nonneg (V x) hz h0
  choose s hs using hsec
  let U : X → X.Opens := fun x => (V x).1
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U s := by
    intro x y
    have hx := hne x
    have hy := hne y
    have : Nonempty (U x ⊓ U y : X.Opens) := ⟨⟨genericPoint X, hgen _ hx, hgen _ hy⟩⟩
    apply X.germToFunctionField_injective (U x ⊓ U y : X.Opens)
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact (hs x).trans (hs y).symm
  obtain ⟨t, ht, -⟩ :=
    X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
      (by intro x _; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩) s hcompat
  refine ⟨t, ?_⟩
  let x : X := (inferInstance : Nonempty X).some
  exact (X.presheaf.germ_res_apply (homOfLE (le_top : U x ≤ ⊤)) (genericPoint X)
    (hgen _ (hne x)) t).symm.trans ((congrArg _ (ht x)).trans (hs x))


end KLOS.Pcore

end
