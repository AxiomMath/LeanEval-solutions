module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageOver
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Geometric properties of the scheme-theoretic image of a morphism of proper schemes over a field

If `A` is proper and geometrically integral over a field `L` and `B` is proper, the image of
`φ : A ⟶ B` is proper and geometrically integral, and `A ⟶ image` is surjective.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace KLOS.AV

variable {L : Type u} [Field L] {A B : Over (Spec (.of L))} (φ : A ⟶ B)
  [IsProper A.hom] [IsProper B.hom]

instance : UniversallyClosed φ.left :=
  have : UniversallyClosed (φ.left ≫ B.hom) := by rw [Over.w φ]; infer_instance
  .of_comp_of_isSeparated _ B.hom

instance : QuasiCompact φ.left := inferInstance

instance : IsSeparated (imageObj φ).hom :=
  inferInstanceAs (IsSeparated (φ.left.imageι ≫ B.hom))

theorem toImageHom_surjective : Function.Surjective (toImageHom φ).left := by
  have hc : IsClosed (Set.range φ.left.toImage) := φ.left.toImage.isClosedMap.isClosed_range
  have hd : DenseRange φ.left.toImage := IsDominant.denseRange (f := φ.left.toImage)
  rw [← Set.range_eq_univ]
  change Set.range φ.left.toImage = Set.univ
  rw [← hc.closure_eq]
  exact hd.closure_eq

instance : IsProper (imageObj φ).hom :=
  inferInstanceAs (IsProper (φ.left.imageι ≫ B.hom))

instance : Surjective (toImageHom φ).left := ⟨toImageHom_surjective φ⟩

theorem geometricallyIntegral_image [GeometricallyIntegral A.hom] :
    GeometricallyIntegral (imageObj φ).hom := by
  have hAr : GeometricallyReduced A.hom := inferInstance
  have hAi : GeometricallyIrreducible A.hom := inferInstance
  have hP : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ Spec (.of L)),
      IsPullback (pullback.fst A.hom y)
        (pullback.map A.hom y (imageObj φ).hom y (toImageHom φ).left (𝟙 _) (𝟙 _)
          (by simp [Over.w (toImageHom φ)]) (by simp))
        (toImageHom φ).left (pullback.fst (imageObj φ).hom y) := fun K _ y =>
    (isPullback_map_left A.hom (imageObj φ).hom y (toImageHom φ).left
      (Over.w (toImageHom φ))).flip
  have hr : GeometricallyReduced (imageObj φ).hom := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
    have hstd := IsSchemeTheoreticallyDominant.of_isPullback (hP K y)
    have hqc : QuasiCompact (pullback.map A.hom y (imageObj φ).hom y (toImageHom φ).left (𝟙 _)
        (𝟙 _) (by simp [Over.w (toImageHom φ)]) (by simp)) :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) (hP K y) inferInstance
    have : IsReduced (pullback A.hom y) :=
      pullback_of_geometrically hAr.geometrically_isReduced K y
    exact hstd.isReduced
  have hi : GeometricallyIrreducible (imageObj φ).hom := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
    have hsurj : Surjective (pullback.map A.hom y (imageObj φ).hom y (toImageHom φ).left (𝟙 _)
        (𝟙 _) (by simp [Over.w (toImageHom φ)]) (by simp)) :=
      MorphismProperty.of_isPullback (P := @Surjective) (hP K y) inferInstance
    have : IrreducibleSpace ↑(pullback A.hom y) :=
      pullback_of_geometrically hAi.geometrically_irreducibleSpace K y
    exact hsurj.surj.irreducibleSpace (Scheme.Hom.continuous _)
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.AV

end
