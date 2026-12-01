module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.CommPoints

set_option maxSynthPendingDepth 3

/-!
# Points of the base change of a group scheme
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory

universe u

attribute [local instance] CategoryTheory.Hom.group

namespace KLOS.Descent

/-- precomposition with an isomorphism, as a group isomorphism of hom-groups into a group object. -/
def precompIsoEquiv {C : Type*} [Category C] [CartesianMonoidalCategory C] {Y Y' : C} (i : Y ≅ Y')
    (J : C) [GrpObj J] : (Y' ⟶ J) ≃* (Y ⟶ J) where
  toFun s := i.hom ≫ s
  invFun s := i.inv ≫ s
  left_inv s := by simp
  right_inv s := by simp
  map_mul' s t := by simp [Hom.mul_def, ← Category.assoc, comp_lift]

variable {S T : Scheme.{u}} (g : T ⟶ S) (J : Over S) [GrpObj J]

/-- `Hom(Y, g^* J) ≃* Hom(g_! Y, J)`. -/
def pullbackHomEquiv (Y : Over T) :
    letI : GrpObj ((Over.pullback g).obj J) := pullbackGrp g J
    (Y ⟶ (Over.pullback g).obj J) ≃* ((Over.map g).obj Y ⟶ J) :=
  letI : GrpObj ((Over.pullback g).obj J) := pullbackGrp g J
  { toFun := ((Over.mapPullbackAdj g).homEquiv Y J).symm
    invFun := ((Over.mapPullbackAdj g).homEquiv Y J)
    left_inv := fun s => by simp
    right_inv := fun s => by simp
    map_mul' := fun a b => KLOS.MordellWeil.Weak.Spreading.homEquiv_pullback_mul g J Y a b }


open KLOS.Neron.Spec

section Rings

variable {A A' R : Type u} [CommRing A] [CommRing A'] [CommRing R] (ι : A →+* A')
  (J : Over (Spec (CommRingCat.of A))) [GrpObj J]

/-- the base change of `J` along `ι : A → A'`. -/
abbrev baseChangeOver : Over (Spec (CommRingCat.of A')) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom ι))).obj J

instance : GrpObj (baseChangeOver ι J) := pullbackGrp _ J

/-- `J'(ψ) ≃* J(ψ ∘ ι)`. -/
def ptsPullback (ψ : A' →+* R) : PtsAt (baseChangeOver ι J) ψ ≃* PtsAt J (ψ.comp ι) :=
  (pullbackHomEquiv (Spec.map (CommRingCat.ofHom ι)) J
    (Over.mk (Spec.map (CommRingCat.ofHom ψ)))).trans
  (precompIsoEquiv (Over.isoMk (Iso.refl _) (by
    simp only [Over.mk_left, Iso.refl_hom, Category.comp_id, Over.mk_hom, Functor.id_obj]
    show 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom ι) = _
    rw [Category.id_comp, ← Spec.map_comp]; rfl) :
    Over.mk (Spec.map (CommRingCat.ofHom (ψ.comp ι))) ≅
      (Over.map (Spec.map (CommRingCat.ofHom ι))).obj
        (Over.mk (Spec.map (CommRingCat.ofHom ψ)))) J)

/-- `J'(A') ≃* J(A')` over `ι`: sections of the base change. -/
def sectionsPullback : Sections (baseChangeOver ι J) ≃* PtsAt J ι :=
  (pullbackHomEquiv (Spec.map (CommRingCat.ofHom ι)) J (𝟙_ (Over (Spec (CommRingCat.of A'))))).trans
  (precompIsoEquiv (Over.isoMk (Iso.refl _) (by
    simp only [Over.mk_left, Iso.refl_hom, Category.comp_id, Over.mk_hom, Functor.id_obj]
    show 𝟙 _ ≫ 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ι) = _
    rw [Category.id_comp, Category.id_comp]) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ≅
      (Over.map (Spec.map (CommRingCat.ofHom ι))).obj (𝟙_ (Over (Spec (CommRingCat.of A'))))) J)

theorem ptsPullback_ofSection (ψ : A' →+* R) (s : Sections (baseChangeOver ι J)) :
    ptsPullback ι J ψ (PtsAt.ofSection _ ψ s) =
      PtsAt.map J ψ rfl (sectionsPullback ι J s) := by
  apply Over.OverMorphism.ext
  simp [ptsPullback, sectionsPullback, pullbackHomEquiv, precompIsoEquiv, PtsAt.ofSection, PtsAt.map, ptsHom]
  rw [Adjunction.homEquiv_naturality_left_symm, Over.comp_left]
  congr 1

theorem ptsPullback_map {R R' : Type u} [CommRing R] [CommRing R'] (ψ : A' →+* R) (ψ' : A' →+* R')
    (φ : R →+* R') (h : φ.comp ψ = ψ') (y : PtsAt (baseChangeOver ι J) ψ) :
    ptsPullback ι J ψ' (PtsAt.map _ φ h y) =
      PtsAt.map J φ (by rw [← RingHom.comp_assoc, h]) (ptsPullback ι J ψ y) := by
  apply Over.OverMorphism.ext
  simp [ptsPullback, pullbackHomEquiv, precompIsoEquiv, PtsAt.map, ptsHom]
  rw [Adjunction.homEquiv_naturality_left_symm, Over.comp_left]
  congr 1

end Rings

open KLOS.Neron.Spec

/-- equal ring maps give isomorphic groups of points. -/
def ptsCongr {A B : Type u} [CommRing A] [CommRing B] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {ψ ψ' : A →+* B} (h : ψ = ψ') : PtsAt J ψ ≃* PtsAt J ψ' := by
  subst h; exact MulEquiv.refl _

theorem ptsCongr_apply {A B : Type u} [CommRing A] [CommRing B] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] {ψ ψ' : A →+* B} (h : ψ = ψ') (x : PtsAt J ψ) :
    ptsCongr J h x = PtsAt.map J (RingHom.id B) ((RingHom.id_comp _).trans h) x := by
  subst h; exact (PtsAt.map_id J x).symm

end KLOS.Descent
end
