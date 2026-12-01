module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Transfer

set_option maxSynthPendingDepth 3

/-!
# The generic fibre of a `SpreadData` is proper

`GenericFibreG` gives natural group isomorphisms `𝒢(T) ≅ A(T)` for `K'`-algebras `T`; via the base
change adjunction these become natural bijections between the `T`-points over `K'` of
`𝒢_{K'}` and of `A_{K'}`, so the valuative criterion transfers (`PtsIso.isProper`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open KLOS.MordellWeil.Weak

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {K' : Type u} [Field K']

/-- Points `Spec T ⟶ X.left` over `K'` are `PtsAt X ψ`. -/
def ptsEquiv (X : Over (Spec (.of K'))) [GrpObj X] {T : Type u} [CommRing T] (ψ : K' →+* T) :
    OverPts X.hom T ψ ≃ PtsAt X ψ where
  toFun u := Over.homMk u.1 (by simpa using u.2)
  invFun w := ⟨w.left, by simpa using Over.w w⟩
  left_inv u := rfl
  right_inv w := by ext; rfl

theorem ptsEquiv_natural (X : Over (Spec (.of K'))) [GrpObj X] {T T' : Type u} [CommRing T]
    [CommRing T'] (ψ : K' →+* T) (ρ : T →+* T') (u : OverPts X.hom T ψ) :
    ptsEquiv X (ρ.comp ψ) ⟨Spec.map (CommRingCat.ofHom ρ) ≫ u.1, by
      rw [Category.assoc, u.2, ← Spec.map_comp]; rfl⟩ =
      PtsAt.map X ρ rfl (ptsEquiv X ψ u) := by
  ext; rfl

variable {K : Type u} [Field K] [Algebra K K'] {R₁ : Type u} [CommRing R₁] [Algebra R₁ K']
  (A : Over (Spec (.of K))) [GrpObj A]

/-- The bijection of `T`-points of `𝒢_{K'}` and `A_{K'}` over `K'`, from the generic fibre. -/
def ptsE (D : SpreadData K' R₁ A) (T : Type u) [CommRing T] (ψ : K' →+* T) :
    OverPts (restrictGrpObj K' D.𝒢).hom T ψ ≃ OverPts (restrictGrpObj K' A).hom T ψ :=
  letI : Algebra K' T := ψ.toAlgebra
  (ptsEquiv _ ψ).trans <| (restrictPts' D.𝒢 ψ (modelHomG K' R₁ T) rfl).toEquiv.trans <|
    (D.gen.e T).toEquiv.trans <|
      (restrictPts' A ψ (genBaseHom K K' T) rfl).symm.toEquiv.trans (ptsEquiv _ ψ).symm

/-- The natural bijection of `K'`-points of `𝒢_{K'}` and `A_{K'}`. -/
def specPtsIso (D : SpreadData K' R₁ A) :
    PtsIso (restrictGrpObj K' D.𝒢).hom (restrictGrpObj K' A).hom where
  e T _ ψ := ptsE A D T ψ
  natural T T' _ _ ψ ρ u := by
    letI : Algebra K' T := ψ.toAlgebra
    letI : Algebra K' T' := (ρ.comp ψ).toAlgebra
    let ρ' : T →ₐ[K'] T' := { ρ with commutes' := fun _ => rfl }
    have hgen := D.gen.natural T T' ρ'
    have e1 := ptsEquiv_natural (restrictGrpObj K' D.𝒢) ψ ρ u
    have e2 := restrictPts'_map D.𝒢 (ψ := ψ) (ψ' := ρ.comp ψ) (ψ₁ := modelHomG K' R₁ T)
      (ψ₁' := modelHomG K' R₁ T') rfl rfl ρ rfl rfl (ptsEquiv _ ψ u)
    have e3 := hgen (restrictPts' D.𝒢 ψ (modelHomG K' R₁ T) rfl (ptsEquiv _ ψ u))
    have key : ptsEquiv _ (ρ.comp ψ) (ptsE A D T' (ρ.comp ψ) ⟨Spec.map (CommRingCat.ofHom ρ) ≫ u.1, by
        rw [Category.assoc, u.2, ← Spec.map_comp]; rfl⟩) =
        PtsAt.map _ ρ rfl (ptsEquiv _ ψ (ptsE A D T ψ u)) := by
      apply (restrictPts' A (ρ.comp ψ) (genBaseHom K K' T') rfl).injective
      have hL := (ptsEquiv (restrictGrpObj K' A) (ρ.comp ψ)).apply_symm_apply
        (((restrictPts' A (ρ.comp ψ) (genBaseHom K K' T') rfl).symm
          (D.gen.e T' (restrictPts' D.𝒢 (ρ.comp ψ) (modelHomG K' R₁ T') rfl
            (ptsEquiv _ (ρ.comp ψ) ⟨Spec.map (CommRingCat.ofHom ρ) ≫ u.1, by
              rw [Category.assoc, u.2, ← Spec.map_comp]; rfl⟩)))))
      have hR := (restrictPts' A ψ (genBaseHom K K' T) rfl).apply_symm_apply
        (D.gen.e T (restrictPts' D.𝒢 ψ (modelHomG K' R₁ T) rfl (ptsEquiv _ ψ u)))
      have e4 := restrictPts'_map A (ψ := ψ) (ψ' := ρ.comp ψ) (ψ₁ := genBaseHom K K' T)
        (ψ₁' := genBaseHom K K' T') rfl rfl ρ rfl rfl (ptsEquiv _ ψ (ptsE A D T ψ u))
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      have hR' : (restrictPts' A ψ (genBaseHom K K' T) rfl)
          (ptsEquiv (restrictGrpObj K' A) ψ (ptsE A D T ψ u)) =
          D.gen.e T (restrictPts' D.𝒢 ψ (modelHomG K' R₁ T) rfl (ptsEquiv _ ψ u)) := hR
      rw [e4, hR']
      exact (congrArg (D.gen.e T') ((congrArg (restrictPts' D.𝒢 (ρ.comp ψ)
        (modelHomG K' R₁ T') rfl) e1).trans e2)).trans e3
    exact congrArg (fun w => w.left) key

/-- **The generic fibre `𝒢_{K'}` of spreading data for an abelian variety is proper.** -/
theorem genericFibre_isProper [AlgebraicGeometry.IsAbelianVariety K A]
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] : IsProper (restrictGrpObj K' D.𝒢).hom := by
  haveI : IsProper A.hom := inferInstance
  haveI : IsProper (pullback.snd A.hom (specAlg K K')) := inferInstance
  haveI : IsProper (restrictGrpObj K' A).hom := inferInstanceAs (IsProper (pullback.snd A.hom (specAlg K K')))
  haveI : QuasiCompact (restrictGrpObj K' D.𝒢).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd D.𝒢.hom (specAlg R₁ K')))
  haveI : QuasiSeparated (restrictGrpObj K' D.𝒢).hom :=
    inferInstanceAs (QuasiSeparated (pullback.snd D.𝒢.hom (specAlg R₁ K')))
  haveI : LocallyOfFiniteType (restrictGrpObj K' D.𝒢).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd D.𝒢.hom (specAlg R₁ K')))
  exact (specPtsIso A D).isProper

end KLOS.MordellWeil.Weak.Spreading.E2c

end
