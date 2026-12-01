module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux3

set_option maxSynthPendingDepth 3

/-!
# Generic lemmas for the inverse `BaseData` along an isomorphism (`resPair_iso_surj`)

For `f' ≫ f = 𝟙` the natural isomorphism `𝟭 ≅ pullback f ⋙ pullback f'` (`pullbackId` followed
by `natIsoGen`) is a monoid homomorphism componentwise and is compatible with the projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.Descent

theorem pullbackId_hom_app_left {Y : Scheme.{u}} (B : Over Y) :
    ((Over.pullbackId (X := Y)).hom.app B).left = pullback.fst B.hom (𝟙 Y) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (𝟙 Y)) (Adjunction.id (C := Over Y))
    (Over.mapId Y).symm.hom B
  have h2 := congrArg (fun φ => φ.left) h
  simp only [Over.homMk_left, Iso.symm_hom, Functor.id_map] at h2
  have hc : ((Over.pullbackId (X := Y)).hom.app B).left =
      (((conjugateEquiv (Over.mapPullbackAdj (𝟙 Y)) Adjunction.id) (Over.mapId Y).inv).app B).left :=
    rfl
  rw [hc]
  have h3 : Adjunction.id.counit.app B = 𝟙 B := rfl
  have h4 : ((Over.mapId Y).inv.app ((Over.pullback (𝟙 Y)).obj B)).left = 𝟙 _ := rfl
  simp only [Over.comp_left, h3, Over.id_left, Category.comp_id, Over.mapPullbackAdj_counit_app,
    Over.homMk_left, h4, Category.id_comp] at h2
  exact h2

section Theta

variable {X Y : Scheme.{u}} (f' : Y ⟶ X) (f : X ⟶ Y) (hf : f' ≫ f = 𝟙 Y)

/-- `𝟭 ≅ pullback f ⋙ pullback f'` when `f' ≫ f = 𝟙`. -/
def thetaGen : 𝟭 (Over Y) ≅ Over.pullback f ⋙ Over.pullback f' :=
  Over.pullbackId.symm ≪≫ natIsoGen f' f (𝟙 Y) hf

theorem thetaGen_isMonHom (B : Over Y) [GrpObj B] :
    IsMonHom (show B ⟶ (Over.pullback f').obj ((Over.pullback f).obj B) from
      (thetaGen f' f hf).hom.app B) := by
  have h1 : IsMonHom ((Over.pullbackId (X := Y)).inv.app B) :=
    isMonHom_natTrans_app (Over.pullbackId (X := Y)).inv B
  have h2 := natIsoGen_isMonHom f' f (𝟙 Y) hf B
  exact instIsMonHomComp ((Over.pullbackId (X := Y)).inv.app B)
    (show (Over.pullback (𝟙 Y)).obj B ⟶ (Over.pullback f').obj ((Over.pullback f).obj B) from
      (natIsoGen f' f (𝟙 Y) hf).hom.app B)

theorem thetaGen_fst (B : Over Y) :
    ((thetaGen f' f hf).hom.app B).left ≫ pullback.fst ((Over.pullback f).obj B).hom f' ≫
      pullback.fst B.hom f = 𝟙 B.left := by
  have h1 := natIsoGen_fst f' f (𝟙 Y) hf B
  have h2 : ((Over.pullbackId (X := Y)).inv.app B).left ≫ pullback.fst B.hom (𝟙 Y) = 𝟙 B.left := by
    rw [← pullbackId_hom_app_left]
    have := (Over.pullbackId (X := Y)).inv_hom_id_app B
    exact congrArg (fun φ => φ.left) this
  have hl : ((thetaGen f' f hf).hom.app B).left =
      ((Over.pullbackId (X := Y)).inv.app B).left ≫ ((natIsoGen f' f (𝟙 Y) hf).hom.app B).left :=
    rfl
  rw [hl, Category.assoc, h1]
  exact h2

end Theta

end KLOS.Descent

end
