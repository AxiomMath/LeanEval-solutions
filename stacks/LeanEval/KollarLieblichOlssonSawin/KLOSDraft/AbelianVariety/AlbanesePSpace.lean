module

public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.DegreeZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbanesePSpaceAux1

set_option maxSynthPendingDepth 3

/-!
# Morphisms that are Zariski-locally projective spaces: closedness and `f_* O = O` (node AV-E2)

If `f : H ⟶ P` is Zariski-locally on `P` a projective space `ℙᵐ_V ⟶ V`, then `f` is proper
(hence a closed map) and `O_P ⟶ f_* O_H` is an isomorphism: for every open `U ⊆ P` the pullback
`Γ(P, U) ⟶ Γ(H, f⁻¹ U)` is bijective.  The second statement reduces (sheaf property, locality on
`P`) to `Γ(ℙᵐ_R, O) = R` for affine `Spec R`, i.e. the degree-zero part of `R[x₀, …, x_m]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {H P : Scheme.{u}} (f : H ⟶ P) (m : ℕ)

/-- A morphism that is Zariski-locally a projective space is a closed map. -/
theorem isClosedMap_of_isLocallyProjectiveSpace
    (hf : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace f m) : IsClosedMap f := by
  have : IsProper f := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
    obtain ⟨V, hyV, e, he⟩ := hf y
    exact ⟨V, hyV, he ▸ (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom _).mpr
      inferInstance⟩
  exact f.isClosedMap

/-- `f_* O_H = O_P` for a morphism that is Zariski-locally a projective space. -/
theorem isIso_app_of_isLocallyProjectiveSpace
    (hf : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace f m) (U : P.Opens) :
    IsIso (f.app U) := by
  refine isIso_app_of_isBasis f
    (B := {W | IsAffineOpen W ∧ ∃ V : P.Opens, W ≤ V ∧ ∃ (e : (f ⁻¹ᵁ V).toScheme ≅
      projectiveSpaceOver m V.toScheme),
      e.hom ≫ (projectiveSpaceOver m V.toScheme ↘ V.toScheme) = f ∣_ V}) ?_ ?_ U
  · refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {U'} x hx => ?_
    obtain ⟨V, hxV, e, he⟩ := hf x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
      (a := x) (show x ∈ ((U' ⊓ V : P.Opens) : Set P) from ⟨hx, hxV⟩) (U' ⊓ V).isOpen
    exact ⟨W, ⟨hW, V, fun y hy => (hWU hy).2, e, he⟩, hxW, fun y hy => (hWU hy).1⟩
  · rintro W ⟨hW, V, hWV, e, he⟩
    have hW' : IsAffineOpen (V.ι ⁻¹ᵁ W) :=
      hW.preimage_of_isOpenImmersion V.ι (by simpa using hWV)
    have himg : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
      simpa [Scheme.Hom.image_preimage_eq_opensRange_inf] using hWV
    have h1 := Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.isIso_app_structureMorphism_projectiveSpaceOver
      m V.toScheme hW'
    have h2 : IsIso ((f ∣_ V).app (V.ι ⁻¹ᵁ W)) := by
      rw [← he, Scheme.Hom.comp_app]
      have h0 := e.hom.isIso_app ((projectiveSpaceOver m V.toScheme ↘ V.toScheme) ⁻¹ᵁ
        (V.ι ⁻¹ᵁ W)) (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h0
    have h3 := morphismRestrict_app f V (V.ι ⁻¹ᵁ W)
    have h4 : IsIso (f.app (V.ι ''ᵁ (V.ι ⁻¹ᵁ W))) := by
      rw [h3] at h2
      have h5 : IsIso (H.presheaf.map
          (eqToHom (image_morphismRestrict_preimage f V (V.ι ⁻¹ᵁ W))).op) :=
        Functor.map_isIso _ _
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h5 h2
    rwa [himg] at h4

end KLOS.AV

end
