module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.PiFibreAlg
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV: geometry of the fibres of a family isomorphic to `Spec (famRing a)`

If `S ≃ₐ[R] famRing a`, the fibre of `Spec S → Spec R` over `𝔭` is, as an arrow over `Spec κ(𝔭)`,
the curve `Spec (famRing b) → Spec κ(𝔭)` with `b` the image of `a` (`fibreArrowIso`); connectedness of
all base changes to fields transfers along such an arrow isomorphism
(`connectedSpace_pullback_of_arrowIso`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace DirichletWeylBound.CharSum

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The fibre of `Spec S → Spec R` over `𝔭`, for `S ≃ₐ[R] famRing a`, as an arrow over `Spec κ(𝔭)`. -/
noncomputable def fibreArrowIso (a : R) (e : S ≃ₐ[R] famRing a) (𝔭 : PrimeSpectrum R) :
    Arrow.mk ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField 𝔭) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom
        (algebraMap 𝔭.asIdeal.ResidueField (famRing (algebraMap R 𝔭.asIdeal.ResidueField a))))) := by
  let e2 : 𝔭.asIdeal.Fiber S ≃ₐ[𝔭.asIdeal.ResidueField] 𝔭.asIdeal.Fiber (famRing a) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := 𝔭.asIdeal.ResidueField)
      (A₁ := 𝔭.asIdeal.ResidueField)) e
  have α2 : Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber S)))) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber (famRing a))))) := by
    refine Arrow.isoMk (Scheme.Spec.mapIso (e2.toRingEquiv.toCommRingCatIso).op.symm) (Iso.refl _) ?_
    simp only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
    show Spec.map e2.toRingEquiv.toCommRingCatIso.inv ≫ _ = _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact e2.symm.commutes x
  exact Spec.fiberToSpecResidueFieldIso R S 𝔭 ≪≫ α2 ≪≫ (Spec.fiberToSpecResidueFieldIso R (famRing a) 𝔭).symm ≪≫
    fibreFamIso a 𝔭

end

/-- Connectedness of base changes transfers along an isomorphism of arrows with a family curve. -/
theorem connectedSpace_pullback_of_arrowIso {Y Z : Scheme.{0}} (f : Y ⟶ Z) {κ : Type} [Field κ] (b : κ)
    (α : Arrow.mk f ≅ Arrow.mk (famStructure κ b)) (K : Type) [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Z) :
    ConnectedSpace ↥(pullback f g) := by
  obtain ⟨h, hh⟩ := Spec.map_surjective (g ≫ α.hom.right)
  letI : Algebra κ K := h.hom.toAlgebra
  have key := connectedSpace_pullback_famStructure b K
  have hh' : Spec.map (CommRingCat.ofHom (algebraMap κ K)) = g ≫ α.hom.right := hh
  rw [hh'] at key
  haveI : IsIso α.hom.left := inferInstance
  haveI : IsIso α.hom.right := inferInstance
  let i := asIso (pullback.map f g (famStructure κ b) (g ≫ α.hom.right) α.hom.left (𝟙 _) α.hom.right
    (by simpa using (Arrow.w α.hom).symm) (by simp))
  exact (i.hom.homeomorph.connectedSpace_iff).2 key

end DirichletWeylBound.CharSum
