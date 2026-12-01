module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Proj

set_option maxSynthPendingDepth 3

/-!
# L2 infrastructure: the classifying maps `cls_β` and their naturality in `R`

`clsMapFor β ψ hβ b : T_ψ ⟶ X_R` is `clsMap` transported along `hβ : β ∘ ψ₀ = ψ`; it is
characterised by its three components (`clsMapFor_pT/pJ/pR`), from which the naturality
`cls_{β' ∘ φ} = cls_{β'} ∘ (prodMap φ)^*` follows.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg restrictPts_left)

section Cls

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
  {R : Type u} [CommRing R] [Algebra (Localization.Away f) R] {L : Type u} [Field L]

/-- `clsMap` transported along an equation `β ∘ ψ₀ = ψ`. -/
def clsMapFor (β : R →+* L) (ψ : Localization.Away f →+* L)
    (hβ : β.comp (algebraMap (Localization.Away f) R) = ψ) (b : PtsAt 𝒥 ψ) :
    baseFibre c π ψ ⟶ prodScheme c π 𝒥 R := by
  subst hβ; exact clsMap c π 𝒥 β b

theorem clsFor_eq (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* L)
    (ψ : Localization.Away f →+* L) (hβ : β.comp (algebraMap (Localization.Away f) R) = ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c π 𝒥 PB β ψ hβ b = pullbackPicardHom (clsMapFor c π 𝒥 β ψ hβ b) PB := by
  subst hβ; rfl

theorem clsMapFor_pT (β : R →+* L) (ψ : Localization.Away f →+* L)
    (hβ : β.comp (algebraMap (Localization.Away f) R) = ψ) (b : PtsAt 𝒥 ψ) :
    clsMapFor c π 𝒥 β ψ hβ b ≫ pT c π 𝒥 R = baseFibreι c π ψ := by
  subst hβ
  have e1 : clsMap c π 𝒥 β b ≫ pullback.fst _ _ = clsAux c π β := pullback.lift_fst _ _ _
  have e2 : clsAux c π β ≫ pullback.fst π _ = baseFibreι c π _ := pullback.lift_fst _ _ _
  change (clsMap c π 𝒥 β b ≫ pullback.fst _ _) ≫ pullback.fst _ _ = _
  rw [e1, e2]

theorem clsMapFor_pR (β : R →+* L) (ψ : Localization.Away f →+* L)
    (hβ : β.comp (algebraMap (Localization.Away f) R) = ψ) (b : PtsAt 𝒥 ψ) :
    clsMapFor c π 𝒥 β ψ hβ b ≫ pR c π 𝒥 R = baseFibreπ c π ψ ≫ Spec.map (CommRingCat.ofHom β) := by
  subst hβ
  have e1 : clsMap c π 𝒥 β b ≫ pullback.fst _ _ = clsAux c π β := pullback.lift_fst _ _ _
  have e2 : clsAux c π β ≫ pullback.snd π _ = baseFibreπ c π _ ≫ Spec.map (CommRingCat.ofHom β) :=
    pullback.lift_snd _ _ _
  change (clsMap c π 𝒥 β b ≫ pullback.fst _ _) ≫ pullback.snd π _ = _
  rw [e1, e2]

theorem clsMapFor_pJ (β : R →+* L) (ψ : Localization.Away f →+* L)
    (hβ : β.comp (algebraMap (Localization.Away f) R) = ψ) (b : PtsAt 𝒥 ψ) :
    clsMapFor c π 𝒥 β ψ hβ b ≫ pJ c π 𝒥 R = baseFibreπ c π ψ ≫ b.left := by
  subst hβ
  have e1 : clsMap c π 𝒥 β b ≫ pullback.snd _ _ =
      baseFibreπ c π _ ≫ ((restrictPts 𝒥 β).symm b).left := pullback.lift_snd _ _ _
  have e2 : ((restrictPts 𝒥 β).symm b).left ≫ jFst 𝒥 R = b.left := by
    have := restrictPts_left 𝒥 (R₂ := R) (ψ := β) ((restrictPts 𝒥 β).symm b)
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  change (clsMap c π 𝒥 β b ≫ pullback.snd _ _) ≫ jFst 𝒥 R = _
  rw [e1, Category.assoc, e2]

variable {R' : Type u} [CommRing R'] [Algebra (Localization.Away f) R'] (φ : R →+* R')
  (hφ : φ.comp (algebraMap (Localization.Away f) R) = algebraMap (Localization.Away f) R')

theorem clsMapFor_natural (β' : R' →+* L) (ψ : Localization.Away f →+* L)
    (h1 : (β'.comp φ).comp (algebraMap (Localization.Away f) R) = ψ)
    (h2 : β'.comp (algebraMap (Localization.Away f) R') = ψ) (b : PtsAt 𝒥 ψ) :
    clsMapFor c π 𝒥 (β'.comp φ) ψ h1 b = clsMapFor c π 𝒥 β' ψ h2 b ≫ prodMap c π 𝒥 φ hφ := by
  apply prod_hom_ext
  · rw [clsMapFor_pT, Category.assoc, prodMap_pT, clsMapFor_pT]
  · rw [clsMapFor_pJ, Category.assoc, prodMap_pJ, clsMapFor_pJ]
  · rw [clsMapFor_pR, Category.assoc, prodMap_pR, ← Category.assoc, clsMapFor_pR, Category.assoc,
      ← Spec.map_comp]
    rfl

theorem clsFor_natural (β' : R' →+* L) (ψ : Localization.Away f →+* L)
    (h1 : (β'.comp φ).comp (algebraMap (Localization.Away f) R) = ψ)
    (h2 : β'.comp (algebraMap (Localization.Away f) R') = ψ) (b : PtsAt 𝒥 ψ)
    (N : (prodScheme c π 𝒥 R).picardGroup) :
    clsFor c π 𝒥 N (β'.comp φ) ψ h1 b =
      clsFor c π 𝒥 (pullbackPicardHom (prodMap c π 𝒥 φ hφ) N) β' ψ h2 b := by
  rw [clsFor_eq, clsFor_eq, clsMapFor_natural c π 𝒥 φ hφ β' ψ h1 h2 b,
    pullbackPicardHom_comp_apply]

end Cls

end KLOS.Neron.Spec.R2.L2

end
