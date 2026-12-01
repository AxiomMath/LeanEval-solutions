module

public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyElliptic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.WeierstrassCurveExists
public import StacksFrontier.AlgebraicGeometry.Curves.Models.SemistableReduction.BaseChange

set_option maxSynthPendingDepth 3

/-!
# Node R2-FIBGEO (helper): the plane cubic of an elliptic curve is geometrically irreducible

For an elliptic Weierstrass curve `W` over a field `K`, `projectionOf W` is proper and smooth with
`H⁰(𝒪) = K` (`GenusOne.bijective_globalSectionsHom`), hence geometrically irreducible
(`geometricallyIrreducible_of_smooth_of_isIso_globalSections`). The fibre of the plane cubic of a
family at a point is isomorphic over the residue field to the plane cubic of the residue equation
(`isPullback_fromSpecResidueField`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace RamanujanPetersson

theorem geometricallyIrreducible_projectionOf_of_isElliptic {K : Type} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] : GeometricallyIrreducible (projectionOf W) := by
  haveI := smoothOfRelativeDimension_projectionOf_of_isElliptic W
  haveI : Smooth (projectionOf W) := SmoothOfRelativeDimension.smooth 1 _
  haveI : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (projectionOf W).appTop) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact GenusOne.bijective_globalSectionsHom _ (finrank_structureSheafCohomology_projectionOf_zero W)
  exact geometricallyIrreducible_of_smooth_of_isIso_globalSections K (projectionOf W)

theorem geomIrr_iso_comp {X Y Z : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (g : Y ⟶ Z)
    [GeometricallyIrreducible g] : GeometricallyIrreducible (e ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
  have h := geometrically_iff_of_isClosedUnderIsomorphisms.mp
    (GeometricallyIrreducible.geometrically_irreducibleSpace (f := g)) K y
  let m : Limits.pullback g y ⟶ Limits.pullback (e ≫ g) y :=
    Limits.pullback.map _ _ _ _ (inv e) (𝟙 _) (𝟙 _) (by simp) (by simp)
  haveI : IsIso m := by dsimp [m]; infer_instance
  haveI : IrreducibleSpace ↥(Limits.pullback g y : Scheme) := h
  exact Function.Surjective.irreducibleSpace (f := m) m.continuous (Scheme.Hom.surjective m)

theorem geometricallyIrreducible_fiberToSpecResidueField {R : Type} [CommRing R]
    (C : WeierstrassCurve R) [C.IsElliptic] (s : Spec (CommRingCat.of R)) :
    GeometricallyIrreducible ((projectionOf C).fiberToSpecResidueField s) := by
  have h := isPullback_fromSpecResidueField C s
  have e : (projectionOf C).fiberToSpecResidueField s =
      h.isoPullback.symm.hom ≫ projectionOf (C.map (residueMapOf s)) :=
    (h.isoPullback_inv_snd).symm
  haveI := geometricallyIrreducible_projectionOf_of_isElliptic (C.map (residueMapOf s))
  rw [e]
  exact @geomIrr_iso_comp _ _ _ h.isoPullback.symm.hom inferInstance _ ‹_›

end RamanujanPetersson
