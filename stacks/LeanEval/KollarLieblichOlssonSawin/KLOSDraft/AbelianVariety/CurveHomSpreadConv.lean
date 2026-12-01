module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

set_option maxSynthPendingDepth 3

/-!
# Composition of base changes as a monoidal isomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj

universe u

namespace KLOS.Descent.Spread

variable {A B C : Scheme.{u}}

theorem pullbackComp_hom_left_fst (a : A ⟶ B) (b : B ⟶ C) (W : Over C) :
    ((Over.pullbackComp a b).hom.app W).left ≫ pullback.fst _ _ ≫ pullback.fst W.hom b =
      pullback.fst W.hom (a ≫ b) := by
  simp [Over.pullbackComp, conjugateIsoEquiv, conjugateEquiv]

/-- Base change along `c = a ≫ b` is base change along `b` then along `a`. -/
def cvIso (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C) :
    (Over.pullback c).obj W ≅ (Over.pullback a).obj ((Over.pullback b).obj W) :=
  eqToIso (congrArg (fun g => (Over.pullback g).obj W) h.symm) ≪≫ (Over.pullbackComp a b).app W

theorem cvIso_hom_left_fst (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C) :
    (cvIso a b c h W).hom.left ≫ pullback.fst _ _ ≫ pullback.fst W.hom b = pullback.fst W.hom c := by
  subst h
  simp only [cvIso, eqToIso_refl, Iso.refl_trans]
  exact pullbackComp_hom_left_fst a b W

theorem cvIso_isMonHom (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C)
    [MonObj W] : IsMonHom (cvIso a b c h W).hom := by
  subst h
  simp only [cvIso, eqToIso_refl, Iso.refl_trans]
  have h1 := (((Functor.mapMonNatIso (Over.pullbackComp a b)).app (Mon.mk W)) ≪≫
    (Functor.mapMonCompIso (F := Over.pullback b) (G := Over.pullback a)).app (Mon.mk W)).hom.isMonHom_hom
  have h2 : (((Functor.mapMonNatIso (Over.pullbackComp a b)).app (Mon.mk W)) ≪≫
    (Functor.mapMonCompIso (F := Over.pullback b) (G := Over.pullback a)).app (Mon.mk W)).hom.hom =
      ((Over.pullbackComp a b).app W).hom := by simp; exact Category.comp_id _
  rw [h2] at h1
  exact h1

theorem cvIso_inv_left_fst (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C) :
    (cvIso a b c h W).inv.left ≫ pullback.fst W.hom c =
      pullback.fst _ a ≫ pullback.fst W.hom b := by
  rw [← cvIso_hom_left_fst a b c h W, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
  simp

/-- A morphism into a base change is determined by its projection to the original object. -/
theorem pb_ext {τ : A ⟶ B} {W : Over B} {Z : Over A} (u v : Z ⟶ (Over.pullback τ).obj W)
    (h : u.left ≫ pullback.fst W.hom τ = v.left ≫ pullback.fst W.hom τ) : u = v := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext h
  have h1 := Over.w u
  have h2 := Over.w v
  simp only [Over.pullback_obj_hom, Over.mk_hom] at h1 h2
  rw [h1, h2]

/-- Building a morphism into a base change from its projection. -/
def pbMk {τ : A ⟶ B} {W : Over B} {Z : Over A} (G : Z.left ⟶ W.left)
    (hG : G ≫ W.hom = Z.hom ≫ τ) : Z ⟶ (Over.pullback τ).obj W :=
  Over.homMk (pullback.lift G Z.hom hG) (pullback.lift_snd _ _ _)

@[simp] theorem pbMk_left_fst {τ : A ⟶ B} {W : Over B} {Z : Over A} (G : Z.left ⟶ W.left)
    (hG : G ≫ W.hom = Z.hom ≫ τ) : (pbMk G hG).left ≫ pullback.fst W.hom τ = G :=
  pullback.lift_fst _ _ _

theorem pullbackMap_left_fst {τ : A ⟶ B} {W W' : Over B} (v : W ⟶ W') :
    ((Over.pullback τ).map v).left ≫ pullback.fst W'.hom τ = pullback.fst W.hom τ ≫ v.left :=
  pullback.lift_fst _ _ _

theorem cvIso_hom_left_fst_snd (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C) :
    (cvIso a b c h W).hom.left ≫ pullback.fst _ a ≫ pullback.snd W.hom b =
      pullback.snd W.hom c ≫ a := by
  have h1 := Over.w (cvIso a b c h W).hom
  simp only [Over.pullback_obj_hom, Over.mk_hom] at h1
  have h2 := pullback.condition (f := (pullback.snd W.hom b)) (g := a)
  show (_ ≫ pullback.fst (pullback.snd W.hom b) a) ≫ pullback.snd W.hom b = _
  rw [Category.assoc, h2, ← Category.assoc, h1]

/-- The map `W_c ⟶ W_b`-part of the comparison is the evident lift. -/
theorem cvIso_hom_left_fst_eq (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) (h : a ≫ b = c) (W : Over C) :
    (cvIso a b c h W).hom.left ≫ pullback.fst _ a =
      pullback.lift (pullback.fst W.hom c) (pullback.snd W.hom c ≫ a) (by
        rw [Category.assoc, h]; exact pullback.condition) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact cvIso_hom_left_fst a b c h W
  · rw [Category.assoc, pullback.lift_snd]
    exact cvIso_hom_left_fst_snd a b c h W

/-- Two morphisms into a double base change agreeing on the projection to the original object are
equal. -/
theorem pb2_ext {a : A ⟶ B} {b : B ⟶ C} {W : Over C} {Z : Over A}
    (u v : Z ⟶ (Over.pullback a).obj ((Over.pullback b).obj W))
    (h : u.left ≫ pullback.fst _ a ≫ pullback.fst W.hom b =
      v.left ≫ pullback.fst _ a ≫ pullback.fst W.hom b) : u = v := by
  apply pb_ext
  apply pullback.hom_ext
  · simpa using h
  · have h1 := Over.w u
    have h2 := Over.w v
    simp only [Over.pullback_obj_hom, Over.mk_hom] at h1 h2
    have c1 := pullback.condition (f := (pullback.snd W.hom b)) (g := a)
    show u.left ≫ pullback.fst (pullback.snd W.hom b) a ≫ pullback.snd W.hom b =
      v.left ≫ pullback.fst (pullback.snd W.hom b) a ≫ pullback.snd W.hom b
    rw [c1, reassoc_of% h1, reassoc_of% h2]

theorem pb_w {τ : A ⟶ B} {W : Over B} {Z : Over A} (e : Z ⟶ (Over.pullback τ).obj W) :
    e.left ≫ pullback.snd W.hom τ = Z.hom := Over.w e

end KLOS.Descent.Spread

end
