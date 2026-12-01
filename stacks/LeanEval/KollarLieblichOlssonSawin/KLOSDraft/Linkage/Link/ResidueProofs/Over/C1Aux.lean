module
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic

set_option maxSynthPendingDepth 3
/-!
# Auxiliary lemmas for step C1

Small lemmas on residue field maps used in step C1 of the residue-field argument: cancellation of
a bijective residue field map along equal points, compatibility of `residueFieldMap` with equality
of morphisms, and bijectivity of residue field maps along sections whose composite is a
preimmersion.

## Main results
* `KLOS.Link.Res.c1_aux_cancel` : cancel a bijective residue field map between equal points.
* `KLOS.Link.Res.c1_eq_of_bij` : two lifts agreeing after `π` agree, given bijectivity on residue
  fields.
* `KLOS.Link.Res.c1_bij_of_section` : if `s ≫ π` is a preimmersion, then `π.residueFieldMap (s z)`
  is bijective.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Limits
universe u
namespace KLOS.Link.Res

theorem c1_aux_cancel {T X : Scheme.{u}} (π : T ⟶ X) (a b : T) (hab : a = b) {K : Type u} [Field K]
    (r1 : T.residueField a ⟶ CommRingCat.of K) (r2 : T.residueField b ⟶ CommRingCat.of K)
    (hb : Function.Bijective (π.residueFieldMap a))
    (hh : π.residueFieldMap a ≫ r1 =
      (Scheme.residueFieldCongr (congrArg π hab)).hom ≫ π.residueFieldMap b ≫ r2) :
    r1 = (Scheme.residueFieldCongr hab).hom ≫ r2 := by
  subst hab
  have : IsIso (π.residueFieldMap a) := by
    rw [← ConcreteCategory.isIso_iff_bijective] at hb; exact hb
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp] at hh ⊢
  exact (cancel_epi _).1 hh

theorem c1_rfm_congr {Y T : Scheme.{u}} {F G : Y ⟶ T} (h : F = G) (y : Y) :
    F.residueFieldMap y = (Scheme.residueFieldCongr (show F y = G y by rw [h])).hom ≫
      G.residueFieldMap y := by
  revert y
  subst h
  intro y
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp]

theorem c1_eq_of_bij {T X Y : Scheme.{u}} (π : T ⟶ X) (g1 g2 : Y ⟶ T) (h : g1 ≫ π = g2 ≫ π)
    (y : Y) (hy : g1 y = g2 y) (hb : Function.Bijective (π.residueFieldMap (g1 y))) :
    Y.fromSpecResidueField y ≫ g1 = Y.fromSpecResidueField y ≫ g2 := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [← Scheme.SpecToEquivOfField_symm_apply (Y.residueField y) T ⟨g1 y, g1.residueFieldMap y⟩,
    ← Scheme.SpecToEquivOfField_symm_apply (Y.residueField y) T ⟨g2 y, g2.residueFieldMap y⟩]
  congr 1
  refine Scheme.SpecToEquivOfField_eq_iff.2 ⟨hy, ?_⟩
  refine c1_aux_cancel π _ _ hy _ _ hb ?_
  have e1 := Scheme.residueFieldMap_comp g1 π y
  have e2 := Scheme.residueFieldMap_comp g2 π y
  have e3 := c1_rfm_congr h y
  simp only at e3
  rw [e1, e2] at e3
  simpa using e3

theorem c1_bij_of_section {Z T X : Scheme.{u}} (π : T ⟶ X) (s : Z ⟶ T) (z : Z)
    [IsPreimmersion (s ≫ π)] : Function.Bijective (π.residueFieldMap (s z)) := by
  have hc := residueFieldMap_bijective (s ≫ π) z
  rw [Scheme.residueFieldMap_comp] at hc
  have hj : Function.Injective (s.residueFieldMap z).hom := (s.residueFieldMap z).hom.injective
  have hc' : Function.Bijective ((s.residueFieldMap z).hom ∘ (π.residueFieldMap (s z)).hom) := hc
  refine ⟨hc'.1.of_comp, fun b => ?_⟩
  obtain ⟨a, ha⟩ := hc'.2 ((s.residueFieldMap z).hom b)
  exact ⟨a, hj ha⟩

end KLOS.Link.Res
end
