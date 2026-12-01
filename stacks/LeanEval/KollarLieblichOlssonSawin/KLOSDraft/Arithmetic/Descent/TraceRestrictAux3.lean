module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux2

set_option maxSynthPendingDepth 3

/-!
# Restriction of group-scheme data: auxiliary lemmas (3)

Pulling back a group object along a composite `f ≫ g` agrees, as a group object, with pulling back
along `f` after `g` (`pullbackComp_isMonHom`, `natIsoGen`); we then transport a homomorphism
`τ : g^*B ⟶ J₁` to `gresτ τ : s^*B ⟶ J₂`, preserving the monoid structure, powers, composition
and pullback squares.

## Main results
* `KLOS.Descent.pullbackComp_isMonHom` : the pullback-composition isomorphism is a monoid
  homomorphism.
* `KLOS.Descent.gresτ_isMonHom` : restricted homomorphisms are monoid homomorphisms.
* `KLOS.Descent.gresτ_pow` : restriction commutes with `n`-th powers.
* `KLOS.Descent.gresτ_isPullback` : restriction yields a pullback square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.Descent

theorem pullbackComp_isMonHom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (B : Over Z) [GrpObj B] :
    IsMonHom (show (Over.pullback (f ≫ g)).obj B ⟶ (Over.pullback f).obj ((Over.pullback g).obj B)
      from (Over.pullbackComp f g).hom.app B) := by
  have h3 := (((Functor.mapGrpNatIso (Over.pullbackComp f g)).app (Grp.mk B)) ≪≫
    (Functor.mapGrpCompIso (F := Over.pullback g) (G := Over.pullback f)).app (Grp.mk B)).hom.hom.isMonHom_hom
  exact h3

/-- `pullback s ≅ pullback g ⋙ pullback f` for `f ≫ g = s`. -/
def natIsoGen {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z) (h : f ≫ g = s) :
    Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
  eqToIso (congrArg (fun g => Over.pullback g) h.symm) ≪≫ Over.pullbackComp f g

theorem natIsoGen_isMonHom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z)
    (h : f ≫ g = s) (B : Over Z) [GrpObj B] :
    IsMonHom (show (Over.pullback s).obj B ⟶ (Over.pullback f).obj ((Over.pullback g).obj B)
      from (natIsoGen f g s h).hom.app B) := by
  subst h
  have : (natIsoGen f g (f ≫ g) rfl).hom.app B = (Over.pullbackComp f g).hom.app B := by
    simp [natIsoGen]
  rw [this]
  exact pullbackComp_isMonHom f g B

theorem natIsoGen_fst {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z)
    (h : f ≫ g = s) (B : Over Z) :
    ((natIsoGen f g s h).hom.app B).left ≫ pullback.fst _ f ≫ pullback.fst B.hom g =
      pullback.fst B.hom s := by
  subst h
  have : (natIsoGen f g (f ≫ g) rfl).hom.app B = (Over.pullbackComp f g).hom.app B := by
    simp [natIsoGen]
  rw [this]
  exact pullbackComp_hom_app_left_fst f g B

theorem natIsoGen_naturality {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z)
    (h : f ≫ g = s) {B B' : Over Z} (u : B' ⟶ B) :
    (Over.pullback s).map u ≫ (natIsoGen f g s h).hom.app B =
      (natIsoGen f g s h).hom.app B' ≫ (Over.pullback f).map ((Over.pullback g).map u) :=
  (natIsoGen f g s h).hom.naturality u

section Gen

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z) (h : f ≫ g = s)

/-- the canonical map `B × X ⟶ B × Y` (generic form of `qMapρ`). -/
def qMapGen (B : Over Z) : Limits.pullback B.hom s ⟶ Limits.pullback B.hom g :=
  pullback.map B.hom s B.hom g (𝟙 _) f (𝟙 _) (by simp) (by simp [← h])

theorem natIsoGen_fst' (B : Over Z) :
    ((natIsoGen f g s h).hom.app B).left ≫ pullback.fst ((Over.pullback g).obj B).hom f =
      qMapGen f g s h B := by
  apply pullback.hom_ext
  · rw [Category.assoc]
    refine (natIsoGen_fst f g s h B).trans ?_
    simp [qMapGen]
  · have hw := Over.w ((natIsoGen f g s h).hom.app B)
    rw [Category.assoc, qMapGen, pullback.map_snd]
    have hw' : ((natIsoGen f g s h).hom.app B).left ≫ pullback.snd ((Over.pullback g).obj B).hom f =
        pullback.snd B.hom s := hw
    have hc := pullback.condition (f := ((Over.pullback g).obj B).hom) (g := f)
    erw [hc]
    rw [reassoc_of% hw']

variable {B : Over Z} [GrpObj B] {J₁ : Over Y} [GrpObj J₁] {J₂ : Over X} [GrpObj J₂]
  (e : J₂ ≅ (Over.pullback f).obj J₁)

/-- the restricted homomorphism (generic form of `resτ`). -/
def gresτ (τ : (Over.pullback g).obj B ⟶ J₁) : (Over.pullback s).obj B ⟶ J₂ :=
  (natIsoGen f g s h).hom.app B ≫ (Over.pullback f).map τ ≫ e.inv

theorem gresτ_isMonHom (τ : (Over.pullback g).obj B ⟶ J₁) [IsMonHom τ] [IsMonHom e.hom] :
    IsMonHom (gresτ f g s h e τ) := by
  haveI : IsMonHom ((Over.pullback f).map τ) := inferInstance
  haveI : IsMonHom e.inv := inferInstance
  haveI h1 := natIsoGen_isMonHom f g s h B
  exact instIsMonHomComp (show (Over.pullback s).obj B ⟶
    (Over.pullback f).obj ((Over.pullback g).obj B) from (natIsoGen f g s h).hom.app B) _

theorem gresτ_pow [IsMonHom e.hom] (τ : (Over.pullback g).obj B ⟶ J₁) (n : ℕ) :
    gresτ f g s h e (τ ^ n) = gresτ f g s h e τ ^ n := by
  haveI : IsMonHom e.inv := inferInstance
  unfold gresτ
  rw [← MonObj.comp_pow, ← MonObj.pow_comp]
  congr 2
  exact map_pow (Functor.homMonoidHom (Over.pullback f) (X := (Over.pullback g).obj B)
    (M := J₁)) τ n

theorem gresτ_comp {B' : Over Z} [GrpObj B'] (u : B' ⟶ B) (τ : (Over.pullback g).obj B ⟶ J₁) :
    gresτ f g s h e ((Over.pullback g).map u ≫ τ) =
      (Over.pullback s).map u ≫ gresτ f g s h e τ := by
  have hn := natIsoGen_naturality f g s h u
  unfold gresτ
  rw [Functor.map_comp]
  exact (congrArg (fun x => (natIsoGen f g s h).hom.app B' ≫ x) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ _) hn.symm).trans
      (Category.assoc _ _ _)))

theorem gresτ_isPullback (τ : (Over.pullback g).obj B ⟶ J₁) :
    IsPullback (((natIsoGen f g s h).hom.app B).left ≫ pullback.fst ((Over.pullback g).obj B).hom f)
      (gresτ f g s h e τ).left τ.left (e.hom.left ≫ pullback.fst J₁.hom f) := by
  refine (KLOS.AV.isPullback_pullback_map f τ).of_iso'
    ((Over.forget _).mapIso ((natIsoGen f g s h).app B)) (Iso.refl _) ((Over.forget _).mapIso e)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp [gresτ]
  · simp
  · simp

end Gen

end KLOS.Descent
end
