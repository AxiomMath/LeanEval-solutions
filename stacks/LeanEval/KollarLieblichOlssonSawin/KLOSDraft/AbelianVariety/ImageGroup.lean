module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageOver

set_option maxSynthPendingDepth 3

/-!
# The scheme-theoretic image of a homomorphism of group schemes over a field is a group scheme
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {L : Type u} [Field L] {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B]
  (φ : A ⟶ B) [IsMonHom φ] [QuasiCompact φ.left]

omit [IsMonHom φ] in
instance isSchemeTheoreticallyDominant_tensorHom_toImageHom :
    IsSchemeTheoreticallyDominant (toImageHom φ ⊗ₘ toImageHom φ).left := by
  rw [Over.tensorHom_left]
  exact isSchemeTheoreticallyDominant_pullback_map _ _ _ _ _ _ (Over.w (toImageHom φ))
    (Over.w (toImageHom φ))

theorem image_hmul (T : Over (Spec (.of L))) (a b : T ⟶ imageObj φ) :
    ∃ c : T ⟶ imageObj φ, c ≫ imageHom φ = (a ≫ imageHom φ) * (b ≫ imageHom φ) := by
  obtain ⟨m, hm⟩ := exists_lift_imageHom φ (toImageHom φ ⊗ₘ toImageHom φ)
    ((imageHom φ ⊗ₘ imageHom φ) ≫ μ[B]) (μ[A] ≫ toImageHom φ) (by
      rw [← Category.assoc, tensorHom_comp_tensorHom, toImageHom_imageHom,
        Category.assoc, toImageHom_imageHom, IsMonHom.mul_hom])
  refine ⟨lift a b ≫ m, ?_⟩
  rw [Category.assoc, hm, Hom.mul_def, ← Category.assoc]
  congr 1
  ext <;> simp

theorem image_hone (T : Over (Spec (.of L))) : ∃ c : T ⟶ imageObj φ, c ≫ imageHom φ = 1 := by
  refine ⟨toUnit T ≫ η[A] ≫ toImageHom φ, ?_⟩
  rw [Hom.one_def]
  simp [IsMonHom.one_hom]

theorem image_hinv (T : Over (Spec (.of L))) (a : T ⟶ imageObj φ) :
    ∃ c : T ⟶ imageObj φ, c ≫ imageHom φ = (a ≫ imageHom φ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_lift_imageHom φ (toImageHom φ) (imageHom φ ≫ ι[B])
    (ι[A] ≫ toImageHom φ) (by
      have h := GrpObj.inv_comp (𝟙 A) φ
      simp only [Hom.inv_def, Category.id_comp] at h
      rw [← Category.assoc, toImageHom_imageHom, Category.assoc, toImageHom_imageHom]
      exact h.symm)
  exact ⟨a ≫ n, by rw [Category.assoc, hn, Hom.inv_def, Category.assoc]⟩

theorem exists_grpObj_image :
    ∃ _ : GrpObj (imageObj φ), IsMonHom (imageHom φ) ∧ IsMonHom (toImageHom φ) := by
  obtain ⟨g, hi⟩ := exists_grpObj_isMonHom (imageHom φ) (image_hmul φ) (image_hone φ)
    (image_hinv φ)
  refine ⟨g, hi, ⟨?_, ?_⟩⟩
  · rw [← cancel_mono (imageHom φ)]
    simp only [Category.assoc, toImageHom_imageHom]
    rw [IsMonHom.one_hom φ, IsMonHom.one_hom (imageHom φ)]
  · rw [← cancel_mono (imageHom φ)]
    simp only [Category.assoc, toImageHom_imageHom]
    rw [IsMonHom.mul_hom φ, IsMonHom.mul_hom (imageHom φ), ← Category.assoc,
      tensorHom_comp_tensorHom, toImageHom_imageHom]

end KLOS.AV

end
