module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Transport
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.CoveringSieves
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardFunctor

set_option maxSynthPendingDepth 3

/-!
# Moving between big fppf sites over `S` and `S'`

Given a morphism `g : S' → S` in a big fppf site `B`, relates objects of the site over `S'`
(`strObj`: a test scheme `T` over `S` with an `S'`-structure `x`) to objects over `S`
(`siteObj`), and identifies morphisms `(T, x) ⟶ P'` with scheme morphisms `T ⟶ P'` over `x`
and with sections of a sheaf `F` over `T`. Used in the Picard-functor descent of the
Mordell–Weil chain.

## Main results
* `KLOS.MordellWeil.Jacobian.PicDescent.siteObj`, `strObj` : the site objects attached to a test
  scheme.
* `KLOS.MordellWeil.Jacobian.PicDescent.strIso` : `Φ (T, x) ≅ T`.
* `KLOS.MordellWeil.Jacobian.PicDescent.strHomEquiv` : morphisms into `P'` are scheme maps over `x`.
* `KLOS.MordellWeil.Jacobian.PicDescent.siteMap`, `strMap` : functoriality in test schemes.
* `KLOS.MordellWeil.Jacobian.PicDescent.Λ` : bijection between morphisms `(T, x) ⟶ P'` and
  sections of `F` over `T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable (B : BigFppfSite.{u}) {S S' : Scheme.{u}} (hS : B.Contains S) (hS' : B.Contains S')

/-- the test scheme of the site attached to a test scheme. -/
abbrev siteObj (T : Over S) [h : Fact (IsTest B T)] : BigFppfOver B S hS :=
  siteObject B S hS h.out T.hom

/-- The `S'`-structure `x` on `T` as an object of the site over `S'`. -/
abbrev strObj (T : Over S) [h : Fact (IsTest B T)] (x : T.left ⟶ S') : BigFppfOver B S' hS' :=
  siteObject B S' hS' h.out x

variable (g : B.obj hS' ⟶ B.obj hS)

/-- `Φ (T, x) ≅ T`. -/
def strIso (T : Over S) [h : Fact (IsTest B T)] (x : T.left ⟶ S')
    (hx : x ≫ B.inclusion.map g = T.hom) :
    (Over.map g).obj (strObj B hS' T x) ≅ siteObj B hS T :=
  Over.isoMk (Iso.refl _) (by
    apply B.inclusion.map_injective
    simp
    exact hx.symm)

theorem hom_preimage {X Y : B.Schemes} (f : B.inclusion.obj X ⟶ B.inclusion.obj Y) :
    (B.inclusion.preimage f).hom = f := B.inclusion.map_preimage f

variable (P' : BigFppfOver B S' hS')

/-- Morphisms `(T, x) ⟶ P'` of the site over `S'` are the scheme morphisms `T ⟶ P'` over `x`. -/
def strHomEquiv (T : Over S) [h : Fact (IsTest B T)] (x : T.left ⟶ S') :
    {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = x} ≃
      (strObj B hS' T x ⟶ P') where
  toFun m := Over.homMk (B.inclusion.preimage (X := B.obj h.out) (Y := P'.left) m.1) (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact m.2)
  invFun a := ⟨B.inclusion.map a.left, by
    have := congrArg B.inclusion.map (Over.w a)
    rw [Functor.map_comp] at this
    exact this⟩
  left_inv m := by
    apply Subtype.ext
    exact B.inclusion.map_preimage (X := B.obj h.out) (Y := P'.left) m.1
  right_inv a := by
    apply Over.OverMorphism.ext
    exact B.inclusion.preimage_map a.left

variable {B hS hS' g P'}
variable (F)

/-- The morphism of the site induced by a morphism of test schemes. -/
def siteMap {T T' : Over S} [h : Fact (IsTest B T)] [h' : Fact (IsTest B T')] (k : T' ⟶ T) :
    siteObj B hS T' ⟶ siteObj B hS T :=
  Over.homMk (B.inclusion.preimage (X := B.obj h'.out) (Y := B.obj h.out) k.left) (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact Over.w k)

/-- The restriction along a morphism of test schemes of an `S'`-structure. -/
def strMap {T T' : Over S} [h : Fact (IsTest B T)] [h' : Fact (IsTest B T')] (k : T' ⟶ T)
    (x : T.left ⟶ S') :
    strObj B hS' T' (k.left ≫ x) ⟶ strObj B hS' T x :=
  Over.homMk (B.inclusion.preimage (X := B.obj h'.out) (Y := B.obj h.out) k.left) (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    rfl)

variable (e : ((Over.map g).op ⋙ F).RepresentableBy P')

/-- The bijection between morphisms `(T, x) ⟶ P'` and sections of `F` over `T`. -/
def Λ (T : Over S) [h : Fact (IsTest B T)] (x : T.left ⟶ S')
    (hx : x ≫ B.inclusion.map g = T.hom) :
    {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = x} ≃
      F.obj (Opposite.op (siteObj B hS T)) :=
  (strHomEquiv B hS' P' T x).trans
    (e.homEquiv.trans (F.mapIso (strIso B hS hS' g T x hx).op).symm.toEquiv)

lemma hx_comp {T T' : Over S} (k : T' ⟶ T) (x : T.left ⟶ S')
    (hx : x ≫ B.inclusion.map g = T.hom) : (k.left ≫ x) ≫ B.inclusion.map g = T'.hom := by
  rw [Category.assoc, hx]
  exact Over.w k

lemma Λ_map (T T' : Over S) [Fact (IsTest B T)] [Fact (IsTest B T')] (k : T' ⟶ T)
    (x : T.left ⟶ S') (hx : x ≫ B.inclusion.map g = T.hom)
    (m : {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = x}) :
    F.map (siteMap k).op (Λ F e T x hx m) =
      Λ F e T' (k.left ≫ x) (hx_comp k x hx)
        ⟨k.left ≫ m.1, by rw [Category.assoc, m.2]⟩ := by
  have hq : (strHomEquiv B hS' P' T' (k.left ≫ x)) ⟨k.left ≫ m.1, by rw [Category.assoc, m.2]⟩ =
      strMap k x ≫ strHomEquiv B hS' P' T x m := by
    apply Over.OverMorphism.ext
    simp only [strHomEquiv, strMap, Equiv.coe_fn_mk, Over.homMk_left, Over.comp_left]
    simp [hom_preimage]
    apply B.inclusion.map_injective
    simp [hom_preimage]
  have hn : siteMap k ≫ (strIso B hS hS' g T x hx).inv =
      (strIso B hS hS' g T' (k.left ≫ x) (hx_comp k x hx)).inv ≫ (Over.map g).map (strMap k x) := by
    apply Over.OverMorphism.ext
    simp [siteMap, strIso, strMap]
  simp only [Λ, Equiv.trans_apply, Iso.toEquiv_fun, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv]
  rw [hq, e.homEquiv_comp]
  have h1 := congrArg (fun q => (F.map q.op))
    hn
  simp only [op_comp, Functor.map_comp] at h1
  have h2 := congrArg (fun q => (ConcreteCategory.hom q) (e.homEquiv (strHomEquiv B hS' P' T x m))) h1
  simpa using h2

lemma Λ_congr (T : Over S) [Fact (IsTest B T)] (x x' : T.left ⟶ S') (h : x = x')
    (hx : x ≫ B.inclusion.map g = T.hom) (hx' : x' ≫ B.inclusion.map g = T.hom)
    (m : {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = x}) :
    Λ F e T x hx m = Λ F e T x' hx' ⟨m.1, h ▸ m.2⟩ := by
  subst h; rfl

/-- the object `V` over `S'` underlying `P'`. -/
abbrev Vobj (P' : BigFppfOver B S' hS') : Over S' := Over.mk (B.inclusion.map P'.hom)

lemma move_w {T : Over S} (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P')) :
    (a.left ≫ B.inclusion.map P'.hom) ≫ B.inclusion.map g = T.hom := by
  have := Over.w a
  simpa using this

lemma move_wb {T : Over S} (b : T ⟶ Over.mk (B.inclusion.map g)) :
    b.left ≫ B.inclusion.map g = T.hom := by
  have := Over.w b
  simpa using this

/-- The section of `F` over `T` determined by `a`. -/
def sec (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P')) : F.obj (Opposite.op (siteObj B hS T)) :=
  Λ F e T _ (move_w a) ⟨a.left, rfl⟩

/-- The move. -/
def moveF (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b : T ⟶ Over.mk (B.inclusion.map g)) :
    T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P') :=
  Over.homMk ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).1 (by
    have := ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).2
    simp only [Functor.id_obj, Functor.const_obj_obj, Over.map_obj_left, Over.map_obj_hom,
      Over.mk_left, Over.mk_hom, Category.assoc]
    rw [reassoc_of% this]
    exact move_wb b)

lemma moveF_left (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b : T ⟶ Over.mk (B.inclusion.map g)) :
    (moveF F e T a b).left = ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).1 := rfl

lemma moveF_base (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b : T ⟶ Over.mk (B.inclusion.map g)) :
    moveF F e T a b ≫ structureMap (B.inclusion.map g) (Vobj P') = b := by
  apply Over.OverMorphism.ext
  exact ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).2

lemma moveF_eq_of_left (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b : T ⟶ Over.mk (B.inclusion.map g)) (m : T.left ⟶ B.inclusion.obj P'.left)
    (hm : m ≫ B.inclusion.map P'.hom = b.left)
    (h : Λ F e T b.left (move_wb b) ⟨m, hm⟩ = sec F e T a) :
    moveF F e T a b = Over.homMk m (by
      simp only [Functor.id_obj, Functor.const_obj_obj, Over.map_obj_left, Over.map_obj_hom,
        Over.mk_left, Over.mk_hom, Category.assoc]
      rw [reassoc_of% hm]
      exact move_wb b) := by
  apply Over.OverMorphism.ext
  rw [moveF_left]
  have : (Λ F e T b.left (move_wb b)).symm (sec F e T a) = ⟨m, hm⟩ := by
    rw [Equiv.symm_apply_eq]; exact h.symm
  rw [this]; rfl

lemma sec_comp (T T' : Over S) [Fact (IsTest B T)] [Fact (IsTest B T')] (k : T' ⟶ T)
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P')) :
    F.map (siteMap k).op (sec F e T a) = sec F e T' (k ≫ a) := by
  unfold sec
  rw [Λ_map]
  exact Λ_congr F e T' _ _ (by simp) _ _ _

instance factV (P' : BigFppfOver B S' hS') :
    Fact (IsTest B ((Over.map (B.inclusion.map g)).obj (Vobj P'))) := ⟨P'.left.property⟩

instance factX : Fact (IsTest B (Over.mk (B.inclusion.map g))) := ⟨(B.obj hS').property⟩

lemma sec_moveF (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b : T ⟶ Over.mk (B.inclusion.map g)) :
    sec F e T (moveF F e T a b) = sec F e T a := by
  have h : (moveF F e T a b).left ≫ B.inclusion.map P'.hom = b.left :=
    congrArg Over.Hom.left (moveF_base F e T a b)
  unfold sec
  rw [Λ_congr F e T _ b.left h (move_w _) (move_wb b) ⟨(moveF F e T a b).left, rfl⟩]
  have : (⟨(moveF F e T a b).left, h⟩ :
      {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = b.left}) =
      (Λ F e T b.left (move_wb b)).symm (sec F e T a) := rfl
  rw [this, Equiv.apply_symm_apply]
  rfl

lemma moveF_refl (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P')) :
    moveF F e T a (a ≫ structureMap (B.inclusion.map g) (Vobj P')) = a := by
  apply Over.OverMorphism.ext
  rw [moveF_left]
  have : (Λ F e T (a ≫ structureMap (B.inclusion.map g) (Vobj P')).left
      (move_wb _)).symm (sec F e T a) = ⟨a.left, rfl⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (Λ_congr F e T _ _ (by rfl) _ _ ⟨a.left, rfl⟩).symm
  rw [this]

lemma moveF_trans (T : Over S) [Fact (IsTest B T)]
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (b c : T ⟶ Over.mk (B.inclusion.map g)) :
    moveF F e T (moveF F e T a b) c = moveF F e T a c := by
  apply Over.OverMorphism.ext
  rw [moveF_left, moveF_left, sec_moveF]

/-- The descent transport attached to `F` and the representation `e`. -/
def transportF : DescentTransportB B (structureMap (B.inclusion.map g) (Vobj P')) where
  move {T} _ a b := moveF F e T a b
  base {T} _ a b := moveF_base F e T a b
  refl {T} _ a := moveF_refl F e T a
  trans {T} _ a b c := moveF_trans F e T a b c
  naturality {T T'} _ _ k a b := by
    have hm : ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).1 ≫ B.inclusion.map P'.hom
        = b.left := ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).2
    refine Eq.trans ?_ (moveF_eq_of_left F e T' (k ≫ a) (k ≫ b)
      (k.left ≫ ((Λ F e T b.left (move_wb b)).symm (sec F e T a)).1)
      (by rw [Category.assoc, hm]; rfl) ?_).symm
    · rfl
    · have := Λ_map F e T T' k b.left (move_wb b) ((Λ F e T b.left (move_wb b)).symm (sec F e T a))
      rw [Equiv.apply_symm_apply, sec_comp] at this
      exact this.symm

end KLOS.MordellWeil.Jacobian.PicDescent

end
