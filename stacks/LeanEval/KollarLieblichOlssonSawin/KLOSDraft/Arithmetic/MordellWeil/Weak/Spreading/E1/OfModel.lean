module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Glue

set_option maxSynthPendingDepth 3

/-!
# Spreading data from a model with a compatible group isomorphism on the generic fibre

If `X/Spec R₁` is a group scheme whose base change to `K'` is isomorphic, as a group scheme, to
`A_{K'}`, then `X` is spreading data for `A`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

section postcomp

variable {Y : Scheme.{u}} {G₁ G₂ : Over Y} [GrpObj G₁] [GrpObj G₂] (e : G₁ ≅ G₂) [IsMonHom e.hom]
  (Z : Over Y)

/-- Postcomposition with a group isomorphism is a group isomorphism on `Hom(Z, -)`. -/
def postcompIso : (Z ⟶ G₁) ≃* (Z ⟶ G₂) where
  toFun a := a ≫ e.hom
  invFun a := a ≫ e.inv
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by
    simp only [Hom.mul_def]
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc]
    congr 1
    ext <;> simp

end postcomp


section ofModel

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {R₁ : Type u} [CommRing R₁]
  [Algebra R₁ K'] (A : Over (Spec (.of K))) [GrpObj A] (X : Over (Spec (.of R₁))) [GrpObj X]
  (β : restrictGrpObj K' X ≅ restrictGrpObj K' A) [IsMonHom β.hom]

/-- The generic fibre data of a model with a compatible isomorphism. -/
def genericFibreOfModel : GenericFibreG K' R₁ X A where
  e T _ _ :=
    (restrictPts' X (algebraMap K' T) (modelHomG K' R₁ T) rfl).symm.trans
      ((postcompIso β (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K' T))))).trans
        (restrictPts' A (algebraMap K' T) (genBaseHom K K' T) rfl))
  natural T T' _ _ _ _ ρ w := by
    simp only [MulEquiv.trans_apply]
    have hmod : ρ.toRingHom.comp (modelHomG K' R₁ T) = modelHomG K' R₁ T' := by
      unfold modelHomG; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap
    have hgen : ρ.toRingHom.comp (genBaseHom K K' T) = genBaseHom K K' T' := by
      unfold genBaseHom; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap
    have h1 : (restrictPts' X (algebraMap K' T') (modelHomG K' R₁ T') rfl).symm
        (PtsAt.map X ρ.toRingHom hmod w) =
        PtsAt.map (restrictGrpObj K' X) ρ.toRingHom ρ.comp_algebraMap
          ((restrictPts' X (algebraMap K' T) (modelHomG K' R₁ T) rfl).symm w) := by
      rw [MulEquiv.symm_apply_eq, restrictPts'_map X (ψ := algebraMap K' T) (ψ' := algebraMap K' T')
        (ψ₁ := modelHomG K' R₁ T) (ψ₁' := modelHomG K' R₁ T') rfl rfl ρ.toRingHom
        ρ.comp_algebraMap hmod]
      simp
    rw [h1]
    have h2 : ∀ u : PtsAt (restrictGrpObj K' X) (algebraMap K' T),
        postcompIso β (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K' T'))))
          (PtsAt.map (restrictGrpObj K' X) ρ.toRingHom ρ.comp_algebraMap u) =
        PtsAt.map (restrictGrpObj K' A) ρ.toRingHom ρ.comp_algebraMap
          (postcompIso β (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K' T)))) u) := by
      intro u
      simp [postcompIso, KLOS.Neron.Spec.PtsAt.map]
    rw [h2, restrictPts'_map A (ψ := algebraMap K' T) (ψ' := algebraMap K' T')
      (ψ₁ := genBaseHom K K' T) (ψ₁' := genBaseHom K K' T') rfl rfl ρ.toRingHom
      ρ.comp_algebraMap hgen]

/-- Spreading data from a model. -/
def spreadDataOfModel : SpreadData K' R₁ A where
  𝒢 := X
  gen := genericFibreOfModel A X β

end ofModel

end KLOS.MordellWeil.Weak.Spreading

end
