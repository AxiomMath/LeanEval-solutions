module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2BC

set_option maxSynthPendingDepth 3

/-!
# Transport helpers for Abel–Jacobi data (isomorphism of curves, composition of base changes)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent.Transport

open KLOS.MordellWeil.Weak.Spreading (pbGrp restrictGrpObj restrictPts specAlg restrictPts_left)

section PbComp

variable {X Y Z : Scheme.{u}} (J : Over Z) [GrpObj J]

/-- Base change along `u ≫ v` is the iterated base change, as an isomorphism of group objects. -/
theorem exists_pbComp_iso (u : X ⟶ Y) (v : Y ⟶ Z) (w : X ⟶ Z) (h : u ≫ v = w) :
    ∃ i : (Over.pullback u).obj ((Over.pullback v).obj J) ≅ (Over.pullback w).obj J,
      IsMonHom i.hom ∧ IsMonHom i.inv := by
  subst h
  let e := Over.pullbackComp u v
  let h : (Over.pullback (u ≫ v)).obj J ⟶ (Over.pullback u).obj ((Over.pullback v).obj J) :=
    e.hom.app J
  let h' : (Over.pullback u).obj ((Over.pullback v).obj J) ⟶ (Over.pullback (u ≫ v)).obj J :=
    e.inv.app J
  let C1 := Functor.mapGrpCompIso (F := Over.pullback v) (G := Over.pullback u)
  have h1 : IsMonHom h := by
    have := (((Functor.mapGrpNatTrans e.hom).app (Grp.mk J)) ≫ C1.hom.app (Grp.mk J)).hom.isMonHom_hom
    have e1 : ((((Functor.mapGrpNatTrans e.hom).app (Grp.mk J)) ≫ C1.hom.app (Grp.mk J)).hom.hom) = h := by
      simp [C1, h]; exact Category.comp_id _
    rw [e1] at this
    exact this
  have h2 : IsMonHom h' := by
    have := (C1.inv.app (Grp.mk J) ≫ ((Functor.mapGrpNatTrans e.inv).app (Grp.mk J))).hom.isMonHom_hom
    have e1 : ((C1.inv.app (Grp.mk J) ≫ ((Functor.mapGrpNatTrans e.inv).app (Grp.mk J))).hom.hom) = h' := by
      simp [C1, h']; exact Category.id_comp _
    rw [e1] at this
    exact this
  exact ⟨⟨h', h, e.inv_hom_id_app J, e.hom_inv_id_app J⟩, h2, h1⟩

end PbComp


section RestrictPts

open KLOS.Neron.Spec (PtsAt)

variable {R₁ R₂ T : Type u} [CommRing R₁] [CommRing R₂] [CommRing T] [Algebra R₁ R₂]
  {G G' : Over (Spec (.of R₁))} [GrpObj G] [GrpObj G']

/-- `restrictPts` is natural in the group scheme. -/
theorem restrictPts_comp_map (φ : G ⟶ G') (φ' : restrictGrpObj R₂ G ⟶ restrictGrpObj R₂ G')
    (hφ : φ'.left ≫ pullback.fst G'.hom (specAlg R₁ R₂) =
      pullback.fst G.hom (specAlg R₁ R₂) ≫ φ.left) (ψ : R₂ →+* T)
    (w : PtsAt (restrictGrpObj R₂ G) ψ) :
    restrictPts G' ψ (w ≫ φ') = restrictPts G ψ w ≫ φ := by
  apply Over.OverMorphism.ext
  have h1 := restrictPts_left (R₂ := R₂) (ψ := ψ) G' (w ≫ φ')
  have h2 := restrictPts_left (R₂ := R₂) (ψ := ψ) G w
  refine h1.trans ?_
  have h3 : (w ≫ φ').left = w.left ≫ φ'.left := rfl
  have h4 : ((restrictPts G ψ w) ≫ φ).left = (restrictPts G ψ w).left ≫ φ.left := rfl
  erw [h3, h4, h2, Category.assoc, hφ]
  exact rfl

theorem ptsMap_id {J : Over (Spec (.of R₁))} [GrpObj J] {ψ : R₁ →+* T}
    (h : (RingHom.id T).comp ψ = ψ) (w : PtsAt J ψ) : PtsAt.map J (RingHom.id T) h w = w := by
  apply Over.OverMorphism.ext
  simp [PtsAt.map, KLOS.Neron.Spec.ptsHom]

theorem ptsMap_of_eq_id {J : Over (Spec (.of R₁))} [GrpObj J] {ψ : R₁ →+* T} (ρ : T →+* T)
    (hρ : ρ = RingHom.id T) (h : ρ.comp ψ = ψ) (w : PtsAt J ψ) : PtsAt.map J ρ h w = w := by
  subst hρ
  exact ptsMap_id h w

end RestrictPts

section ExtIso

open KLOS.Neron.Spec

variable {K : Type u} [Field K] {C₁ C₂ : Scheme.{u}} {f₁ : C₁ ⟶ Spec (CommRingCat.of K)}
  {f₂ : C₂ ⟶ Spec (CommRingCat.of K)} (e : C₁ ≅ C₂) (he : e.hom ≫ f₂ = f₁)

/-- An isomorphism of `K`-curves induces an isomorphism of their base changes. -/
def extIso {L : Type u} [Field L] (φ : K →+* L) : extCurve f₁ φ ≅ extCurve f₂ φ :=
  asIso (pullback.map f₁ (Spec.map (CommRingCat.ofHom φ)) f₂ (Spec.map (CommRingCat.ofHom φ))
    e.hom (𝟙 _) (𝟙 _) (by simp [he]) (by simp))

include he in
theorem extIso_hom_snd {L : Type u} [Field L] (φ : K →+* L) :
    (extIso e he φ).hom ≫ extCurveπ f₂ φ = extCurveπ f₁ φ := by
  simp [extIso]

include he in
theorem extIso_hom_fst {L : Type u} [Field L] (φ : K →+* L) :
    (extIso e he φ).hom ≫ extCurveι f₂ φ = extCurveι f₁ φ ≫ e.hom := by
  simp [extIso]

include he in
theorem extIso_inv_snd {L : Type u} [Field L] (φ : K →+* L) :
    (extIso e he φ).inv ≫ extCurveπ f₁ φ = extCurveπ f₂ φ := by
  rw [Iso.inv_comp_eq]; exact (extIso_hom_snd e he φ).symm

include he in
theorem extIso_inv_fst {L : Type u} [Field L] (φ : K →+* L) :
    (extIso e he φ).inv ≫ extCurveι f₁ φ = extCurveι f₂ φ ≫ e.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, extIso_hom_fst e he, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end ExtIso


section TransportAJ

open KLOS.Neron.Spec

variable {K : Type u} [Field K] {C₁ C₂ : Scheme.{u}} {f₁ : C₁ ⟶ Spec (CommRingCat.of K)}
  {f₂ : C₂ ⟶ Spec (CommRingCat.of K)}

/-- The degree-zero classes of `ext f₂ φ` and `ext f₁ φ` are identified by an isomorphism of
curves `C₁ ≅ C₂`. -/
def extPic (e : C₁ ≅ C₂) (he : e.hom ≫ f₂ = f₁) {L : Type u} [Field L] (φ : K →+* L) :
    Multiplicative (picDegZero (extCurveπ f₂ φ)) ≃* Multiplicative (picDegZero (extCurveπ f₁ φ)) :=
  picDegZeroEquiv (extIso e he φ) _ _ (extIso_hom_snd e he φ)

theorem extPic_apply (e : C₁ ≅ C₂) (he : e.hom ≫ f₂ = f₁) {L : Type u} [Field L] (φ : K →+* L)
    (x : picDegZero (extCurveπ f₂ φ)) :
    ((Multiplicative.toAdd (extPic e he φ (Multiplicative.ofAdd x)) : picDegZero (extCurveπ f₁ φ)) :
      (extCurve f₁ φ).picardGroup) = pullbackPicardHom (extIso e he φ).hom x.1 := rfl

/-- **Transport of Abel–Jacobi data along an isomorphism of curves** over `K`. -/
def CurveAJ.transport (e : C₁ ≅ C₂) (he : e.hom ≫ f₂ = f₁) (G : CurveAJ f₁) : CurveAJ f₂ where
  J := G.J
  grp := inferInstance
  comm := inferInstance
  abelian := inferInstance
  aj := fun {L} _ φ hφ => (G.aj φ hφ).comp (extPic e he φ).toMonoidHom
  aj_injective := fun {L} _ φ hφ => (G.aj_injective φ hφ).comp (extPic e he φ).injective
  aj_surjective := fun {L} _ φ hφ hpt y => by
    obtain ⟨σ, hσ⟩ := hpt
    obtain ⟨z, hz⟩ := G.aj_surjective φ hφ ⟨σ ≫ (extIso e he φ).inv, by
      rw [Category.assoc, extIso_inv_snd]; exact hσ⟩ y
    refine ⟨(extPic e he φ).symm z, ?_⟩
    show G.aj φ hφ ((extPic e he φ) ((extPic e he φ).symm z)) = y
    rw [MulEquiv.apply_symm_apply, hz]
  aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx => by
    let gt : extCurve f₁ φ' ⟶ extCurve f₁ φ := (extIso e he φ').hom ≫ g ≫ (extIso e he φ).inv
    have ha : gt ≫ extCurveπ f₁ φ = extCurveπ f₁ φ' ≫ Spec.map (CommRingCat.ofHom ρ) := by
      simp only [gt, Category.assoc, extIso_inv_snd e he, hg1]
      rw [← Category.assoc, extIso_hom_snd]
    have hb : gt ≫ extCurveι f₁ φ = extCurveι f₁ φ' := by
      simp only [gt, Category.assoc, extIso_inv_fst e he]
      rw [← Category.assoc g, hg2, ← Category.assoc, extIso_hom_fst e he φ', Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hc : pullbackPicardHom gt
        ((extPic e he φ (Multiplicative.ofAdd x) : Multiplicative _).toAdd : picDegZero _) =
        ((extPic e he φ' (Multiplicative.ofAdd x')).toAdd : picDegZero _) := by
      show pullbackPicardHom gt (pullbackPicardHom (extIso e he φ).hom x.1) =
        pullbackPicardHom (extIso e he φ').hom x'.1
      rw [← hx]
      simp only [gt, pullbackPicardHom_comp_apply]
      rw [pullbackPicardHom_inv_pullbackPicardHom]
    exact G.aj_natural φ hφ ρ φ' hφ' h gt ha hb _ _ hc

end TransportAJ

end KLOS.Descent.Transport

end
