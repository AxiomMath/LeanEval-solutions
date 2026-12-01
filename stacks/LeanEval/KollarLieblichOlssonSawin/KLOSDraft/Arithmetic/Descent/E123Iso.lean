module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreGroup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda

set_option maxSynthPendingDepth 3

/-!
# A natural group isomorphism on points over `K'` gives an isomorphism of group schemes

`GenericFibreG` (natural group isomorphisms `𝒜(T) ≅ A'(T)` for `K'`-algebras `T`) yields an
isomorphism `𝒜_{K'} ≅ A'` of group schemes over `K'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open KLOS.MordellWeil.Weak KLOS.MordellWeil.Weak.Spreading KLOS.Descent

universe u

namespace KLOS.Descent.E123

variable {K' : Type u} [Field K'] {Abar : Type u} [CommRing Abar] [Algebra Abar K']
  (𝒜 : Over (Spec (.of Abar))) [GrpObj 𝒜] (A' : Over (Spec (.of K'))) [GrpObj A']
  (GF : GenericFibreG K' Abar 𝒜 A')

/-- The natural group isomorphism `𝒜_{K'}(θ) ≅ A'(θ)` for `θ : K' →+* R`. -/
def ηe {R : Type u} [CommRing R] (θ : K' →+* R) :
    PtsAt (restrictGrpObj K' 𝒜) θ ≃* PtsAt A' θ :=
  letI : Algebra K' R := θ.toAlgebra
  (restrictPts' 𝒜 θ (modelHomG K' Abar R) rfl).trans
    ((GF.e R).trans (ptsCongr A' (show genBaseHom K' K' R = θ from RingHom.comp_id θ)))


theorem ηe_nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : K' →+* R) (θ' : K' →+* R')
    (φ : R →+* R') (h : φ.comp θ = θ') (x : PtsAt (restrictGrpObj K' 𝒜) θ) :
    ηe 𝒜 A' GF θ' (PtsAt.map (restrictGrpObj K' 𝒜) φ h x) =
      PtsAt.map A' φ h (ηe 𝒜 A' GF θ x) := by
  subst h
  letI : Algebra K' R := θ.toAlgebra
  letI : Algebra K' R' := (φ.comp θ).toAlgebra
  let ρ' : R →ₐ[K'] R' := { φ with commutes' := fun _ => rfl }
  have hmod : φ.comp (modelHomG K' Abar R) = modelHomG K' Abar R' := rfl
  unfold ηe
  simp only [MulEquiv.trans_apply]
  rw [restrictPts'_map (R₁ := Abar) (R₂ := K') 𝒜 (ψ := θ) (ψ' := φ.comp θ)
    (ψ₁ := modelHomG K' Abar R) (ψ₁' := modelHomG K' Abar R') rfl rfl φ rfl hmod x]
  have := GF.natural R R' ρ' (restrictPts' 𝒜 θ (modelHomG K' Abar R) rfl x)
  refine (congrArg (ptsCongr A' _) this).trans ?_
  exact (ptsCongr_map (J := A') _ _ φ _ _ _).symm


theorem ηe_symm_nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : K' →+* R) (θ' : K' →+* R')
    (φ : R →+* R') (h : φ.comp θ = θ') (y : PtsAt A' θ) :
    (ηe 𝒜 A' GF θ').symm (PtsAt.map A' φ h y) =
      PtsAt.map (restrictGrpObj K' 𝒜) φ h ((ηe 𝒜 A' GF θ).symm y) := by
  apply (ηe 𝒜 A' GF θ').injective
  rw [MulEquiv.apply_symm_apply, ηe_nat 𝒜 A' GF θ θ' φ h, MulEquiv.apply_symm_apply]

include GF in
theorem exists_iso_of_genericFibreG :
    ∃ φ : restrictGrpObj K' 𝒜 ⟶ A', IsIso φ ∧ IsMonHom φ := by
  obtain ⟨ρ, hρ⟩ := exists_hom_of_pts_natTrans (restrictGrpObj K' 𝒜) A'
    (fun R _ θ => ηe 𝒜 A' GF θ) (fun θ θ' φ h x => ηe_nat 𝒜 A' GF θ θ' φ h x)
  obtain ⟨σ, hσ⟩ := exists_hom_of_pts_natTrans A' (restrictGrpObj K' 𝒜)
    (fun R _ θ => (ηe 𝒜 A' GF θ).symm) (fun θ θ' φ h x => ηe_symm_nat 𝒜 A' GF θ θ' φ h x)
  refine ⟨ρ, ⟨σ, ?_, ?_⟩, ?_⟩
  · apply hom_ext_pts
    intro R _ θ z
    rw [← Category.assoc, hρ, hσ, MulEquiv.symm_apply_apply, Category.comp_id]
  · apply hom_ext_pts
    intro R _ θ z
    rw [← Category.assoc, hσ, hρ, MulEquiv.apply_symm_apply, Category.comp_id]
  · refine ⟨?_, ?_⟩
    · apply hom_ext_pts
      intro R _ θ z
      have hz : z = CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
      have e1 : (z ≫ MonObj.one : PtsAt (restrictGrpObj K' 𝒜) θ) = 1 := by rw [Hom.one_def, hz]
      have e2 : (z ≫ MonObj.one : PtsAt A' θ) = 1 := by rw [Hom.one_def, hz]
      rw [← Category.assoc, e1, e2, hρ, map_one]
    · apply hom_ext_pts
      intro R _ θ z
      have e1 : (z ≫ MonObj.mul : PtsAt (restrictGrpObj K' 𝒜) θ) =
          (z ≫ CartesianMonoidalCategory.fst _ _) * (z ≫ CartesianMonoidalCategory.snd _ _) := by
        rw [Hom.mul_def]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      have e2 : (z ≫ (ρ ⊗ₘ ρ) ≫ MonObj.mul : PtsAt A' θ) =
          ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) * ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) := by
        have : z ≫ (ρ ⊗ₘ ρ) = CartesianMonoidalCategory.lift
            ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [← Category.assoc, this, Hom.mul_def]
      rw [← Category.assoc, e1, hρ, e2, hρ, hρ, map_mul]

end KLOS.Descent.E123

end
