module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GeometricallyIrreducibleOfConnected
public import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage

set_option maxSynthPendingDepth 3

/-!
# Transfer of geometric irreducibility along a surjective closed immersion
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Lsim.Dense.GeomIrred

/-- Geometric irreducibility passes to the source of a surjective closed immersion. -/
theorem geometricallyIrreducible_comp_of_surjective {Y Z S : Scheme.{u}} (g : Y ⟶ Z) (h : Z ⟶ S)
    [IsClosedImmersion g] [Surjective g] [GeometricallyIrreducible h] :
    GeometricallyIrreducible (g ≫ h) := by
  refine ⟨fun K _ y W fst snd hp => ?_⟩
  have hP : IrreducibleSpace (pullback h y : Scheme.{u}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := h) y (pullback.fst _ _)
      (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  let u : W ⟶ (pullback h y : Scheme.{u}) :=
    pullback.lift (fst ≫ g) snd (by rw [Category.assoc, hp.w])
  have hsq : IsPullback u fst (pullback.fst h y) g := by
    refine IsPullback.of_right (h₁₂ := pullback.snd h y) (h₂₂ := h) (v₁₃ := y) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback h y).flip
    rw [pullback.lift_snd]; exact hp.flip
  haveI : IsClosedImmersion u := MorphismProperty.of_isPullback hsq.flip ‹IsClosedImmersion g›
  haveI : Surjective u := MorphismProperty.of_isPullback hsq.flip ‹Surjective g›
  let e := u.isEmbedding.toHomeomorphOfSurjective u.surjective
  exact e.symm.surjective.irreducibleSpace e.symm.continuous

open KLOS.Bertini.Tuple in
/-- Geometric irreducibility of a closed subscheme `J` implies that of every reduced closed
subscheme `ι : Zs ⟶ X` with the same underlying set. -/
theorem geometricallyIrreducible_of_range_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (J : X.IdealSheafData) (hJ : GI f J) {Zs : Scheme.{u}}
    [IsReduced Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
    (hr : Set.range ι = (J.support : Set X)) : GeometricallyIrreducible (ι ≫ f) := by
  have hker : J ≤ ι.ker := by
    rw [Stacks.Chow.ker_eq_vanishingIdeal_support_of_isReduced ι]
    refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 ?_
    show ((ι.ker.support : Set X)) ⊆ (J.support : Set X)
    rw [Stacks.AffineClosedUnion.support_ker_eq_range, hr]
  have H : J.subschemeι.ker ≤ ι.ker := by rwa [Scheme.IdealSheafData.ker_subschemeι]
  set g := IsClosedImmersion.lift J.subschemeι ι H with hg
  have hgι : g ≫ J.subschemeι = ι := IsClosedImmersion.lift_fac _ _ H
  haveI : IsClosedImmersion g := by
    haveI : IsClosedImmersion (g ≫ J.subschemeι) := by rw [hgι]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion g J.subschemeι
  haveI : Surjective g := by
    refine ⟨fun y => ?_⟩
    have : J.subschemeι y ∈ Set.range ι := by
      rw [hr, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := this
    refine ⟨z, J.subschemeι.isEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hgι]; exact hz
  haveI : GeometricallyIrreducible (J.subschemeι ≫ f) := hJ
  have := geometricallyIrreducible_comp_of_surjective g (J.subschemeι ≫ f)
  rwa [← Category.assoc, hgι] at this

end KLOS.Lsim.Dense.GeomIrred

end
