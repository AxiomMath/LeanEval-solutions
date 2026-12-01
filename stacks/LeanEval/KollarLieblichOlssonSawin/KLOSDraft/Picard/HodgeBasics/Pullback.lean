module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Birational
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance

set_option maxSynthPendingDepth 3

/-!
# Projection formula for a proper birational morphism of surfaces (helper for `Picard/Hodge`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

/-- The scheme-theoretic image of a proper birational morphism is all of the target. -/
theorem birational_image_data {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] [IsIntegral X] [IsIntegral Xt]
    (π : Xt ⟶ X) (hπ : π ≫ f = ft) [IsProper π] (hbir : IsBirational π) :
    IsIso (𝟙 Xt ≫ π).imageι ∧
      topologicalKrullDim (𝟙 Xt ≫ π).image = topologicalKrullDim X := by
  have hs := hbir.surjective'
  have : Surjective (𝟙 Xt ≫ π) := by
    rw [Category.id_comp]; exact ⟨hs⟩
  have : Surjective (𝟙 Xt ≫ π).imageι := surjective_imageι (𝟙 Xt ≫ π)
  have : IsIso (𝟙 Xt ≫ π).imageι :=
    isIso_of_isClosedImmersion_of_surjective (𝟙 Xt ≫ π).imageι
  refine ⟨this, ?_⟩
  exact (IsHomeomorph.topologicalKrullDim_eq (𝟙 Xt ≫ π).imageι
      (isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨(𝟙 Xt ≫ π).imageι.isEmbedding, (𝟙 Xt ≫ π).imageι.surjective⟩))

theorem intersectionNumber_pullback_birational {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] [IsIntegral X] [IsIntegral Xt]
    (hd : topologicalKrullDim X ≤ 2) (hdt : topologicalKrullDim Xt ≤ 2)
    (π : Xt ⟶ X) (hπ : π ≫ f = ft) [IsProper π] (hbir : IsBirational π)
    (L : Fin 2 → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k ft (𝟙 Xt) 2 hdt (fun j => (Scheme.Modules.pullback π).obj (L j)) =
      intersectionNumber k f (𝟙 X) 2 hd L := by
  obtain ⟨hiso, hdim⟩ := birational_image_data (k := k) (f := f) π hπ hbir
  by_cases hlt : topologicalKrullDim X < 2
  · rw [intersectionNumber_eq_zero_of_topologicalKrullDim_lt k f (𝟙 X) 2 hd hlt]
    exact intersectionNumber_pullback_eq_zero k ft f π hπ (𝟙 Xt) 2 hdt _ (hdim ▸ hlt)
  · have hX2 : topologicalKrullDim X = 2 := le_antisymm hd (not_lt.mp hlt)
    have hXt2 : topologicalKrullDim Xt = 2 := by
      refine le_antisymm hdt ?_
      rw [← hX2]
      exact Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
        π π.continuous hbir.surjective' (Or.inl π.isClosedMap.specializingMap)
    have hIm : topologicalKrullDim (𝟙 Xt ≫ π).image = (2 : ℕ) := hdim.trans (by simpa using hX2)
    have hpull := intersectionNumber_pullback_eq_degreeOver_mul k ft f π hπ (𝟙 Xt) 2
      (by simpa using hXt2) L hIm
    haveI := hbir.isDominant'
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsIntegral (𝟙 Xt ≫ π).image := Stacks.Chow.isIntegral_image (𝟙 Xt ≫ π)
    have : IsProper (𝟙 Xt ≫ π).toImage := Stacks.Chow.isProper_toImage (𝟙 Xt ≫ π)
    have hdeg : degreeOver (𝟙 Xt ≫ π).toImage = 1 := by
      rw [← degreeOver_eq_degreeOver_of_isIso π (𝟙 Xt ≫ π).toImage (𝟙 Xt ≫ π).imageι
        ((𝟙 Xt ≫ π).toImage_imageι.trans (Category.id_comp π))]
      exact hbir.degreeOver_eq_one'
    have hint : intersectionNumber k f (𝟙 Xt ≫ π).imageι 2 hIm.le L =
        intersectionNumber k f (𝟙 X) 2 hd L :=
      intersectionNumber_eq_intersectionNumber_id k f (𝟙 Xt ≫ π).imageι 2 hIm.le hd L
    rw [hpull, hdeg, hint, Nat.cast_one, one_mul]

end KLOS

end
