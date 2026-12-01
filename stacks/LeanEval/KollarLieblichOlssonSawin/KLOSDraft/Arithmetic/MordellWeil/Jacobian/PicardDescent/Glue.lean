module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Move
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.DescendedScheme

set_option maxSynthPendingDepth 3

/-!
# Representability of an fppf sheaf via descent: the gluing step

Setting: `B` a big fppf site, `S' → S` a flat, locally finitely presented surjection (the cover
`X0`), `F` a sheaf of types on `BigFppfOver B S` whose pullback to `S'` is represented by `P'`
(`e : ((Over.map g).op ⋙ F).RepresentableBy P'`). The representing object carries a canonical
descent datum `Ddat e` along `g`; given a descended scheme `Q` for it and a universal section `u`
of `F` over `Q`, we show that `u` induces a bijection between morphisms `T ⟶ Q` and `F(T)`
(`theta_bijective`), by checking the comparison morphism `Phi u` from the representable sheaf is
locally injective and locally surjective on the covering `T ×_S S' → T`.

## Main results
* `KLOS.MordellWeil.Jacobian.PicDescent.Ddat` : the descent datum attached to the representation.
* `KLOS.MordellWeil.Jacobian.PicDescent.ptEquiv`, `theta_bijective` : points of the descended
  scheme versus sections of `F`.
* `KLOS.MordellWeil.Jacobian.PicDescent.isLocallyInjective_Phi`, `isLocallySurjective_Phi`.
* `KLOS.MordellWeil.Jacobian.PicDescent.representableBy_of_glue` : `F` is representable by the
  descended scheme; used in `PicardDescent.Abstract`.

## References
* The Picard-scheme part of the Lang–Néron argument (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {B : BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
  {g : B.obj hS' ⟶ B.obj hS}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1)} {P' : BigFppfOver B S' hS'}
  (e : ((Over.map g).op ⋙ F).RepresentableBy P')

/-- The descent datum attached to the representation. -/
abbrev Ddat : DescentDatum (B.inclusion.map g) :=
  transportDescentDataB (B := B) (B.inclusion.map g) (Vobj P') (transportF F e)

variable (Q : (Ddat e).Descended)

lemma sec_eq_of_proj_eq (T : Over S) [Fact (IsTest B T)]
    (p₁ p₂ : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P'))
    (h : p₁.left ≫ Q.proj = p₂.left ≫ Q.proj) : sec F e T p₁ = sec F e T p₂ := by
  let lx : T ⟶ Over.mk (B.inclusion.map g) :=
    Over.homMk (p₂.left ≫ B.inclusion.map P'.hom) (move_w p₂)
  have hact := transportDescentDataB_act (B := B) (B.inclusion.map g) (Vobj P')
    (transportF F e) p₁ lx
  have hinv := DescentDatum.Descended.proj_act Q p₁ lx
  have heq : moveF F e T p₁ lx = p₂ := by
    apply Over.OverMorphism.ext
    apply Q.isPullback.hom_ext
    · exact congrArg Over.Hom.left (moveF_base F e T p₁ lx)
    · rw [hact] at hinv
      exact hinv.trans h
  rw [← heq, sec_moveF]

/-- A flat, locally finitely presented, surjective morphism of the site generates a covering sieve. -/
lemma generate_singleton_mem {A U : BigFppfOver B S hS} (c : A ⟶ U)
    (hflat : Flat (B.inclusion.map c.left))
    (hlfp : LocallyOfFinitePresentation (B.inclusion.map c.left))
    (hsurj : Surjective (B.inclusion.map c.left)) :
    Sieve.generate (Presieve.singleton c) ∈ BigFppfOver.topology B S hS U := by
  have h := mem_topology_of_family B S hS (U := U) (I := PUnit.{u + 2}) (fun _ => A.left)
    (fun _ => c.left) (fun _ => hflat) (fun _ => hlfp)
    (fun x => by obtain ⟨y, hy⟩ := hsurj.surj x; exact ⟨PUnit.unit, y, hy⟩)
  refine GrothendieckTopology.superset_covering _ ?_ h
  rintro V k ⟨T, a, b, ⟨i⟩, rfl⟩
  let isoA : (Over.mk (c.left ≫ U.hom) : BigFppfOver B S hS) ≅ A :=
    Over.isoMk (Iso.refl _) (by simpa using (Over.w c))
  refine ⟨A, a ≫ isoA.hom, c, ?_, ?_⟩
  · exact Presieve.singleton_self c
  · apply Over.OverMorphism.ext
    simp [isoA]

lemma siteMap_comp {T T' T'' : Over S} [Fact (IsTest B T)] [Fact (IsTest B T')]
    [Fact (IsTest B T'')] (k : T'' ⟶ T') (l : T' ⟶ T) :
    siteMap (hS := hS) (k ≫ l) = siteMap (hS := hS) k ≫ siteMap (hS := hS) l := by
  apply Over.OverMorphism.ext
  apply B.inclusion.map_injective
  simp [siteMap, hom_preimage]

variable [Fact (IsTest B Q.base)]

/-- the structure morphism of the descended scheme, as a morphism of test schemes. -/
def k0 : (Over.map (B.inclusion.map g)).obj (Vobj P') ⟶ Q.base :=
  Over.homMk Q.proj (by
    have := Q.isPullback.w
    simp only [Over.map_obj_left, Over.map_obj_hom, Over.mk_hom, Category.assoc]
    exact this.symm)

variable [Surjective (B.inclusion.map g)] [Flat (B.inclusion.map g)]
  [LocallyOfFinitePresentation (B.inclusion.map g)]

/-- the test scheme underlying an object of the site. -/
abbrev toTest (Z : BigFppfOver B S hS) : Over S := Over.mk (B.inclusion.map Z.hom)

instance (Z : BigFppfOver B S hS) : Fact (IsTest B (toTest Z)) := ⟨Z.left.property⟩

/-- the morphism of test schemes underlying a morphism of the site into a test scheme. -/
def toTestMap {Z : BigFppfOver B S hS} {T : Over S} [Fact (IsTest B T)]
    (p : Z ⟶ siteObj B hS T) : toTest Z ⟶ T :=
  Over.homMk (B.inclusion.map p.left) (by
    have := congrArg B.inclusion.map (Over.w p)
    rw [Functor.map_comp] at this
    exact this)

lemma map_sec (T : Over S) [Fact (IsTest B T)] (Z : BigFppfOver B S hS)
    (p : Z ⟶ siteObj B hS T)
    (a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P')) :
    F.map p.op (sec F e T a) = sec F e (toTest Z) (toTestMap p ≫ a) := by
  have : p = siteMap (hS := hS) (toTestMap p) := by
    apply Over.OverMorphism.ext
    exact (B.inclusion.preimage_map p.left).symm
  have h := sec_comp F e T (toTest Z) (toTestMap p) a
  rw [← this] at h
  exact h

lemma exists_u (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) :
    ∃ u : F.obj (op (siteObj B hS Q.base)),
      F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _) := by
  have hk : B.inclusion.map (siteMap (hS := hS) (k0 e Q)).left = Q.proj := by
    simp [siteMap, hom_preimage, k0]
    rfl
  have hs : Surjective Q.proj := MorphismProperty.of_isPullback Q.isPullback inferInstance
  have hf : Flat Q.proj := MorphismProperty.of_isPullback Q.isPullback inferInstance
  have hl : LocallyOfFinitePresentation Q.proj :=
    MorphismProperty.of_isPullback Q.isPullback inferInstance
  have hcov := generate_singleton_mem (siteMap (hS := hS) (k0 e Q))
    (by rw [hk]; exact hf)
    (by rw [hk]; exact hl)
    (by rw [hk]; exact hs)
  have hsh := ((isSheaf_iff_isSheaf_of_type _ _).1 hF).isSheafFor _ hcov
  rw [Presieve.isSheafFor_singleton] at hsh
  obtain ⟨y, hy, -⟩ := hsh (sec F e _ (𝟙 _)) (by
    intro Z p₁ p₂ hp
    rw [map_sec e _ Z p₁, map_sec e _ Z p₂]
    apply sec_eq_of_proj_eq e Q
    have h1 := congrArg (fun q => B.inclusion.map q.left) hp
    simp only [Over.comp_left, Functor.map_comp] at h1
    simp only [Over.comp_left, Category.comp_id, toTestMap, Over.homMk_left]
    rw [← hk]
    exact h1)
  exact ⟨y, hy⟩

/-- Evaluation of the universal section. -/
def theta (u : F.obj (op (siteObj B hS Q.base))) (T : Over S) [Fact (IsTest B T)]
    (t : T ⟶ Q.base) : F.obj (op (siteObj B hS T)) :=
  F.map (siteMap (hS := hS) t).op u

/-- Morphisms to the descended scheme are the points of `V` over a given `S'`-structure. -/
def ptEquiv (T : Over S) (x : T.left ⟶ S') (hx : x ≫ B.inclusion.map g = T.hom) :
    (T ⟶ Q.base) ≃ {m : T.left ⟶ B.inclusion.obj P'.left // m ≫ B.inclusion.map P'.hom = x} where
  toFun t := ⟨Q.isPullback.lift x t.left (by rw [hx]; exact (Over.w t).symm),
    Q.isPullback.lift_fst _ _ _⟩
  invFun m := Over.homMk (m.1 ≫ Q.proj) (by
    have h2 : (Ddat e).over.hom ≫ B.inclusion.map g = Q.proj ≫ Q.base.hom := Q.isPullback.w
    have h3 : m.1 ≫ B.inclusion.map P'.hom = x := m.2
    show (m.1 ≫ Q.proj) ≫ Q.base.hom = T.hom
    calc (m.1 ≫ Q.proj) ≫ Q.base.hom = m.1 ≫ (Q.proj ≫ Q.base.hom) := Category.assoc _ _ _
      _ = m.1 ≫ ((Ddat e).over.hom ≫ B.inclusion.map g) := congrArg (fun z => m.1 ≫ z) h2.symm
      _ = (m.1 ≫ B.inclusion.map P'.hom) ≫ B.inclusion.map g := (Category.assoc _ _ _).symm
      _ = T.hom := by rw [h3, hx])
  left_inv t := by
    apply Over.OverMorphism.ext
    exact Q.isPullback.lift_snd _ _ _
  right_inv m := by
    apply Subtype.ext
    show Q.isPullback.lift x (m.1 ≫ Q.proj) _ = m.1
    apply Q.isPullback.hom_ext
    · exact (Q.isPullback.lift_fst _ _ _).trans m.2.symm
    · exact Q.isPullback.lift_snd _ _ _

lemma theta_ptEquiv (u : F.obj (op (siteObj B hS Q.base)))
    (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _))
    (T : Over S) [Fact (IsTest B T)] (x : T.left ⟶ S') (hx : x ≫ B.inclusion.map g = T.hom)
    (t : T ⟶ Q.base) :
    theta e Q u T t = Λ F e T x hx (ptEquiv e Q T x hx t) := by
  let m := ptEquiv e Q T x hx t
  let a : T ⟶ (Over.map (B.inclusion.map g)).obj (Vobj P') := Over.homMk m.1 (by
    have h3 : m.1 ≫ B.inclusion.map P'.hom = x := m.2
    show m.1 ≫ (B.inclusion.map P'.hom ≫ B.inclusion.map g) = T.hom
    rw [← Category.assoc, h3, hx])
  have hta : a ≫ k0 e Q = t := by
    apply Over.OverMorphism.ext
    exact (ptEquiv e Q T x hx).symm_apply_apply t ▸ rfl
  have h1 : theta e Q u T t = sec F e T a := by
    unfold theta
    rw [← hta, siteMap_comp, op_comp, Functor.map_comp]
    change F.map (siteMap (hS := hS) a).op (F.map (siteMap (hS := hS) (k0 e Q)).op u) = _
    rw [hu, sec_comp, Category.comp_id]
  rw [h1]
  unfold sec
  exact Λ_congr F e T (a.left ≫ B.inclusion.map P'.hom) x m.2 (move_w _) hx ⟨a.left, rfl⟩

section Cover

variable (g) in
/-- the base `S'` as a test scheme over `S` -/
abbrev X0 : Over S := Over.mk (B.inclusion.map g)

lemma prodFst_eq (T0 : Over S) :
    (prod.fst : T0 ⨯ X0 (g := g) ⟶ T0).left =
      (Over.prodLeftIsoPullback T0 (X0 (g := g))).hom ≫
        pullback.fst T0.hom (B.inclusion.map g) :=
  (Over.prodLeftIsoPullback_hom_fst _ _).symm

instance prodFst_flat (T0 : Over S) : Flat (prod.fst : T0 ⨯ X0 (g := g) ⟶ T0).left := by
  rw [prodFst_eq]; infer_instance

instance prodFst_lfp (T0 : Over S) :
    LocallyOfFinitePresentation (prod.fst : T0 ⨯ X0 (g := g) ⟶ T0).left := by
  rw [prodFst_eq]; infer_instance

instance prodFst_surj (T0 : Over S) : Surjective (prod.fst : T0 ⨯ X0 (g := g) ⟶ T0).left := by
  rw [prodFst_eq]; infer_instance

instance factX0 : Fact (IsTest B (X0 (g := g))) := ⟨(B.obj hS').property⟩

lemma cover_mem (T : BigFppfOver B S hS) :
    Sieve.generate (Presieve.singleton (siteMap (hS := hS)
      (prod.fst : toTest T ⨯ X0 (g := g) ⟶ toTest T))) ∈ BigFppfOver.topology B S hS T := by
  have hk : B.inclusion.map (siteMap (hS := hS) (prod.fst : toTest T ⨯ X0 (g := g) ⟶ toTest T)).left
      = (prod.fst : toTest T ⨯ X0 (g := g) ⟶ toTest T).left := by
    simp [siteMap, hom_preimage]
  exact generate_singleton_mem _ (by rw [hk]; infer_instance) (by rw [hk]; infer_instance)
    (by rw [hk]; infer_instance)

end Cover

/-- Morphisms of the site between test schemes are morphisms of test schemes. -/
def fromSite {T T2 : Over S} [Fact (IsTest B T)] [Fact (IsTest B T2)]
    (p : siteObj B hS T ⟶ siteObj B hS T2) : T ⟶ T2 :=
  Over.homMk (B.inclusion.map p.left) (by
    have := congrArg B.inclusion.map (Over.w p)
    rw [Functor.map_comp] at this
    exact this)

lemma siteMap_fromSite {T T2 : Over S} [Fact (IsTest B T)] [Fact (IsTest B T2)]
    (p : siteObj B hS T ⟶ siteObj B hS T2) : siteMap (hS := hS) (fromSite p) = p := by
  apply Over.OverMorphism.ext
  exact B.inclusion.preimage_map p.left

lemma fromSite_siteMap {T T2 : Over S} [h : Fact (IsTest B T)] [h2 : Fact (IsTest B T2)]
    (t : T ⟶ T2) : fromSite (siteMap (hS := hS) t) = t := by
  apply Over.OverMorphism.ext
  exact B.inclusion.map_preimage (X := B.obj h.out) (Y := B.obj h2.out) t.left

/-- Morphisms between test objects `T`, `T2` of `Over S` correspond bijectively to morphisms of the associated site objects. -/
def siteHomEquiv (T T2 : Over S) [Fact (IsTest B T)] [Fact (IsTest B T2)] :
    (T ⟶ T2) ≃ (siteObj B hS T ⟶ siteObj B hS T2) where
  toFun := siteMap
  invFun := fromSite
  left_inv := fromSite_siteMap
  right_inv := siteMap_fromSite

lemma theta_bijective (u : F.obj (op (siteObj B hS Q.base)))
    (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _))
    (T : Over S) [Fact (IsTest B T)] (x : T.left ⟶ S') (hx : x ≫ B.inclusion.map g = T.hom) :
    Function.Bijective (fun p : siteObj B hS T ⟶ siteObj B hS Q.base => F.map p.op u) := by
  have h : (fun p : siteObj B hS T ⟶ siteObj B hS Q.base => F.map p.op u) =
      (Λ F e T x hx) ∘ (ptEquiv e Q T x hx) ∘ (siteHomEquiv (hS := hS) T Q.base).symm := by
    funext p
    simp only [Function.comp]
    rw [← theta_ptEquiv e Q u hu T x hx]
    unfold theta
    rw [siteHomEquiv]
    simp only [Equiv.coe_fn_symm_mk]
    rw [siteMap_fromSite]
  rw [h]
  exact ((Λ F e T x hx).bijective.comp (ptEquiv e Q T x hx).bijective).comp
    (siteHomEquiv (hS := hS) T Q.base).symm.bijective

section Final

variable (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
  (u : F.obj (op (siteObj B hS Q.base)))
  (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _))

/-- the comparison morphism from the representable sheaf. -/
def Phi (u : F.obj (op (siteObj B hS Q.base))) :
    (yoneda.obj (siteObj B hS Q.base) ⋙ uliftFunctor.{u + 1}) ⟶ F where
  app T := TypeCat.ofHom (fun t => F.map t.down.op u)
  naturality {T T'} f := by
    ext t
    change F.map (f.unop ≫ t.down).op u = F.map f (F.map t.down.op u)
    rw [op_comp, F.map_comp]
    rfl

lemma Phi_app {T : BigFppfOver B S hS} (t : T ⟶ siteObj B hS Q.base) :
    (Phi e Q u).app (op T) ⟨t⟩ = F.map t.op u := rfl

variable (g) in
/-- the covering object attached to an object of the site. -/
abbrev cov (T : BigFppfOver B S hS) : Over S := toTest T ⨯ X0 (g := g)

variable (g) in
/-- the covering morphism. -/
abbrev covMap (T : BigFppfOver B S hS) : siteObj B hS (cov g T) ⟶ T :=
  siteMap (hS := hS) (prod.fst : cov g T ⟶ toTest T)

lemma cover_bijective (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _))
    (T : BigFppfOver B S hS) :
    Function.Bijective (fun p : siteObj B hS (cov g T) ⟶ siteObj B hS Q.base => F.map p.op u) :=
  theta_bijective e Q u hu (cov g T) (prod.snd : cov g T ⟶ X0 (g := g)).left
    (by simpa using Over.w (prod.snd : cov g T ⟶ X0 (g := g)))

lemma isLocallyInjective_Phi (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _)) :
    Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) (Phi e Q u) := by
  constructor
  intro T x y hxy
  refine GrothendieckTopology.superset_covering _ ?_ (cover_mem (g := g) T.unop)
  rintro Y f ⟨Z, h, c, hc, rfl⟩
  cases hc
  have h1 : F.map (covMap g T.unop ≫ x.down).op u = F.map (covMap g T.unop ≫ y.down).op u := by
    have := congrArg (fun z => F.map (covMap g T.unop).op z) hxy
    simpa [Phi, Functor.map_comp] using this
  have h2 := (cover_bijective e Q u hu T.unop).1 h1
  show (ULift.up (h ≫ covMap g T.unop ≫ x.down) : ULift _) = ULift.up (h ≫ covMap g T.unop ≫ y.down)
  rw [h2]

lemma isLocallySurjective_Phi (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Phi e Q u) := by
  constructor
  intro T s
  refine GrothendieckTopology.superset_covering _ ?_ (cover_mem (g := g) T)
  rintro Y f ⟨Z, h, c, hc, rfl⟩
  cases hc
  obtain ⟨p, hp⟩ := (cover_bijective e Q u hu T).2 (F.map (covMap g T).op s)
  refine ⟨ULift.up (h ≫ p), ?_⟩
  change F.map (h ≫ p).op u = F.map (h ≫ covMap g T).op s
  rw [op_comp, F.map_comp, op_comp, F.map_comp]
  change F.map h.op (F.map p.op u) = F.map h.op (F.map (covMap g T).op s)
  exact congrArg _ hp

/-- A sheaf `F` on the big fppf site over `S` with a compatible section `u` glued from local data is represented by the site object of `Q.base`. -/
def representableBy_of_glue (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hu : F.map (siteMap (hS := hS) (k0 e Q)).op u = sec F e _ (𝟙 _)) :
    F.RepresentableBy (siteObj B hS Q.base) := by
  let J := BigFppfOver.topology B S hS
  let G1 : Sheaf J (Type (u + 1)) := GrothendieckTopology.uliftYoneda.{u + 1} J |>.obj
    (siteObj B hS Q.base)
  let G2 : Sheaf J (Type (u + 1)) := ⟨F, hF⟩
  let φ : G1 ⟶ G2 := ⟨Phi e Q u⟩
  haveI : Sheaf.IsLocallyInjective φ := isLocallyInjective_Phi e Q u hu
  haveI : Sheaf.IsLocallySurjective φ := isLocallySurjective_Phi e Q u hu
  haveI : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨inferInstance, inferInstance⟩
  have hbij : ∀ T : BigFppfOver B S hS,
      Function.Bijective (fun t : T ⟶ siteObj B hS Q.base => F.map t.op u) := by
    intro T
    haveI : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf J _).map φ))
    haveI : IsIso (φ.hom.app (op T)) := NatIso.isIso_app_of_isIso φ.hom (op T)
    have hb := ConcreteCategory.bijective_of_isIso (φ.hom.app (op T))
    exact hb.comp ULift.up_bijective
  exact
    { homEquiv := fun {T} => Equiv.ofBijective _ (hbij T)
      homEquiv_comp := fun {T T'} f t => by
        change F.map (f ≫ t).op u = F.map f.op (F.map t.op u)
        rw [op_comp, F.map_comp]; rfl }

end Final

end KLOS.MordellWeil.Jacobian.PicDescent

end
