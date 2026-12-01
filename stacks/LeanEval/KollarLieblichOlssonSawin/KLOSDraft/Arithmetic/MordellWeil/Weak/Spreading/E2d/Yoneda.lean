module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Transfer
public import Mathlib.AlgebraicGeometry.Gluing

set_option maxSynthPendingDepth 3

/-!
# Schemes with naturally bijective `K'`-points on all rings are isomorphic

A `PtsIso g h` (natural bijections `G(T)_{K'} ≃ H(T)_{K'}` for all rings `T`) yields a morphism
`G ⟶ H` over `K'`, by gluing over an affine cover of `G`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2d

open KLOS.MordellWeil.Weak.Spreading.E2c

variable {K' : Type u} [Field K'] {G H : Scheme.{u}} {g : G ⟶ Spec (.of K')}
  {h : H ⟶ Spec (.of K')}

/-- The ring map `K' → R` corresponding to `Spec R ⟶ Spec K'`. -/
def structHom {R : CommRingCat.{u}} (x : Spec R ⟶ Spec (.of K')) : K' →+* R :=
  (Spec.preimage x).hom

theorem structHom_spec {R : CommRingCat.{u}} (x : Spec R ⟶ Spec (.of K')) :
    x = Spec.map (CommRingCat.ofHom (structHom x)) :=
  (Spec.map_preimage x).symm

/-- The image of an `R`-point of `G` over `K'` in `H`. -/
def Φ (E : PtsIso g h) {R : CommRingCat.{u}} (u : Spec R ⟶ G) : Spec R ⟶ H :=
  (E.e R (structHom (u ≫ g)) ⟨u, structHom_spec _⟩).1

theorem Φ_comp (E : PtsIso g h) {R : CommRingCat.{u}} (u : Spec R ⟶ G) : Φ E u ≫ h = u ≫ g :=
  (E.e R (structHom (u ≫ g)) ⟨u, structHom_spec _⟩).2.trans (structHom_spec _).symm

theorem Φ_eq (E : PtsIso g h) {R : CommRingCat.{u}} (u : Spec R ⟶ G) (ψ : K' →+* R)
    (hu : u ≫ g = Spec.map (CommRingCat.ofHom ψ)) :
    Φ E u = (E.e R ψ ⟨u, hu⟩).1 := by
  have : structHom (u ≫ g) = ψ := by
    have h1 := (structHom_spec (u ≫ g)).symm.trans hu
    have := Spec.map_injective h1
    exact congrArg (fun f => f.hom) this
  subst this
  rfl

theorem Φ_natural (E : PtsIso g h) {R R' : CommRingCat.{u}} (v : Spec R' ⟶ Spec R)
    (u : Spec R ⟶ G) : Φ E (v ≫ u) = v ≫ Φ E u := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : R ⟶ R', v = Spec.map ρ := ⟨Spec.preimage v, (Spec.map_preimage v).symm⟩
  obtain ⟨ψ, hu⟩ : ∃ ψ : K' →+* R, u ≫ g = Spec.map (CommRingCat.ofHom ψ) :=
    ⟨_, structHom_spec (u ≫ g)⟩
  have h2 : (Spec.map ρ ≫ u) ≫ g = Spec.map (CommRingCat.ofHom (ρ.hom.comp ψ)) := by
    rw [Category.assoc, hu, ← Spec.map_comp]; rfl
  rw [Φ_eq E _ _ h2, Φ_eq E u _ hu]
  exact E.natural R R' ψ ρ.hom ⟨u, hu⟩

variable {Z : Scheme.{u}}

theorem Φ_compat (E : PtsIso g h) (z : Z ⟶ G) (x y : Z.affineCover.I₀) :
    pullback.fst (Z.affineCover.f x) (Z.affineCover.f y) ≫ Φ E (Z.affineCover.f x ≫ z) =
      pullback.snd (Z.affineCover.f x) (Z.affineCover.f y) ≫ Φ E (Z.affineCover.f y ≫ z) := by
  refine Scheme.Cover.hom_ext (pullback (Z.affineCover.f x) (Z.affineCover.f y)).affineCover
    _ _ fun i => ?_
  have hc : ((pullback (Z.affineCover.f x) (Z.affineCover.f y)).affineCover.f i ≫
      pullback.fst (Z.affineCover.f x) (Z.affineCover.f y)) ≫ Z.affineCover.f x =
      ((pullback (Z.affineCover.f x) (Z.affineCover.f y)).affineCover.f i ≫
      pullback.snd (Z.affineCover.f x) (Z.affineCover.f y)) ≫ Z.affineCover.f y := by
    simp only [Category.assoc, pullback.condition]
  calc _ = (_ ≫ pullback.fst (Z.affineCover.f x) (Z.affineCover.f y)) ≫
        Φ E (Z.affineCover.f x ≫ z) := (Category.assoc _ _ _).symm
    _ = Φ E ((_ ≫ pullback.fst (Z.affineCover.f x) (Z.affineCover.f y)) ≫
        Z.affineCover.f x ≫ z) := (Φ_natural E _ _).symm
    _ = Φ E ((_ ≫ pullback.snd (Z.affineCover.f x) (Z.affineCover.f y)) ≫
        Z.affineCover.f y ≫ z) := congrArg (Φ E) (by have := congrArg (· ≫ z) hc; simp only [Category.assoc] at this ⊢; exact this)
    _ = _ := Φ_natural E _ _
    _ = _ := Category.assoc _ _ _

/-- Extension of `Φ` to arbitrary schemes over `G`, by gluing over an affine cover. -/
def Ext (E : PtsIso g h) (z : Z ⟶ G) : Z ⟶ H :=
  Z.affineCover.glueMorphisms (fun x => Φ E (Z.affineCover.f x ≫ z)) (Φ_compat E z)

theorem f_Ext (E : PtsIso g h) (z : Z ⟶ G) (x : Z.affineCover.I₀) :
    Z.affineCover.f x ≫ Ext E z = Φ E (Z.affineCover.f x ≫ z) :=
  Scheme.Cover.ι_glueMorphisms _ _ _ _

theorem Ext_comp (E : PtsIso g h) (z : Z ⟶ G) : Ext E z ≫ h = z ≫ g := by
  refine Scheme.Cover.hom_ext Z.affineCover _ _ fun x => ?_
  exact (congrArg (Z.affineCover.f x ≫ ·) (rfl : Ext E z ≫ h = Ext E z ≫ h)).trans
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (f_Ext E z x)).trans (Φ_comp E _))).trans
      (Category.assoc _ _ _))

theorem comp_Ext (E : PtsIso g h) (z : Z ⟶ G) {R : CommRingCat.{u}} (a : Spec R ⟶ Z) :
    a ≫ Ext E z = Φ E (a ≫ z) := by
  refine Scheme.Cover.hom_ext (Z.affineCover.pullback₁ a) _ _ fun x => ?_
  have hm := Scheme.Cover.pullbackHom_map Z.affineCover a x
  refine Scheme.Cover.hom_ext ((Z.affineCover.pullback₁ a).X x).affineCover _ _ fun j => ?_
  have hb : (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ a =
      (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫ Z.affineCover.f x := by
    exact (Category.assoc _ _ _).trans ((congrArg (fun t => ((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ t) hm.symm).trans (Category.assoc _ _ _).symm)
  have e0 : ((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x ≫ a ≫ Ext E z =
      ((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ a) ≫ Ext E z := by simp only [Category.assoc]
  have e1 : ((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ a) ≫ Ext E z =
      (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          (Z.affineCover.f x ≫ Ext E z) :=
    (congrArg (· ≫ Ext E z) hb).trans (Category.assoc _ _ _)
  have e2 : (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          (Z.affineCover.f x ≫ Ext E z) =
      (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          Φ E (Z.affineCover.f x ≫ z) :=
    congrArg ((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫ ·) (f_Ext E z x)
  have e3 : (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          Φ E (Z.affineCover.f x ≫ z) =
      Φ E (((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          Z.affineCover.f x) ≫ z) :=
    (Φ_natural E _ _).symm.trans (congrArg (Φ E) (Category.assoc _ _ _).symm)
  have e4 : Φ E (((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ Z.affineCover.pullbackHom a x) ≫
          Z.affineCover.f x) ≫ z) =
      Φ E (((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ a) ≫ z) :=
    congrArg (fun t => Φ E (t ≫ z)) hb.symm
  have e5 : Φ E (((((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ a) ≫ z) =
      (((Z.affineCover.pullback₁ a).X x).affineCover.f j ≫ (Z.affineCover.pullback₁ a).f x) ≫ Φ E (a ≫ z) :=
    (congrArg (Φ E) (Category.assoc _ _ _)).trans (Φ_natural E _ _)
  exact e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (Category.assoc _ _ _))))))

/-- The inverse of a natural bijection of points. -/
def _root_.KLOS.MordellWeil.Weak.Spreading.E2c.PtsIso.symm' (E : PtsIso g h) : PtsIso h g where
  e T _ ψ := (E.e T ψ).symm
  natural T T' _ _ ψ ρ v := by
    have hn := E.natural T T' ψ ρ ((E.e T ψ).symm v)
    have h2 : E.e T' (ρ.comp ψ) ⟨Spec.map (CommRingCat.ofHom ρ) ≫ ((E.e T ψ).symm v).1, by
        rw [Category.assoc, ((E.e T ψ).symm v).2, ← Spec.map_comp]; rfl⟩ =
        ⟨Spec.map (CommRingCat.ofHom ρ) ≫ v.1, by
          rw [Category.assoc, v.2, ← Spec.map_comp]; rfl⟩ :=
      Subtype.ext (by rw [hn]; simp)
    exact congrArg Subtype.val ((Equiv.symm_apply_eq _).2 h2.symm)

theorem Φ_symm_Φ (E : PtsIso g h) {R : CommRingCat.{u}} (u : Spec R ⟶ G) :
    Φ E.symm' (Φ E u) = u := by
  obtain ⟨ψ, hu⟩ : ∃ ψ : K' →+* R, u ≫ g = Spec.map (CommRingCat.ofHom ψ) :=
    ⟨_, structHom_spec (u ≫ g)⟩
  have hu' : Φ E u ≫ h = Spec.map (CommRingCat.ofHom ψ) := (Φ_comp E u).trans hu
  rw [Φ_eq E.symm' (Φ E u) ψ hu']
  have : (⟨Φ E u, hu'⟩ : OverPts h R ψ) = E.e R ψ ⟨u, hu⟩ := Subtype.ext (Φ_eq E u ψ hu)
  rw [this]
  exact congrArg Subtype.val ((E.e R ψ).symm_apply_apply ⟨u, hu⟩)

theorem Φ_Φ_symm (E : PtsIso g h) {R : CommRingCat.{u}} (v : Spec R ⟶ H) :
    Φ E (Φ E.symm' v) = v := Φ_symm_Φ E.symm' v

/-- A natural bijection of `K'`-points gives an isomorphism of the schemes over `K'`. -/
def isoOfPtsIso (E : PtsIso g h) : G ≅ H where
  hom := Ext E (𝟙 G)
  inv := Ext E.symm' (𝟙 H)
  hom_inv_id := by
    refine Scheme.Cover.hom_ext G.affineCover _ _ fun x => ?_
    have h1 : G.affineCover.f x ≫ Ext E (𝟙 G) = Φ E (G.affineCover.f x) :=
      (f_Ext E (𝟙 G) x).trans (congrArg (Φ E) (Category.comp_id _))
    have h2 : Φ E (G.affineCover.f x) ≫ Ext E.symm' (𝟙 H) =
        Φ E.symm' (Φ E (G.affineCover.f x)) :=
      (comp_Ext E.symm' (𝟙 H) (Φ E (G.affineCover.f x))).trans
        (congrArg (Φ E.symm') (Category.comp_id _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Ext E.symm' (𝟙 H)) h1).trans
      (h2.trans ((Φ_symm_Φ E _).trans (Category.comp_id _).symm)))
  inv_hom_id := by
    refine Scheme.Cover.hom_ext H.affineCover _ _ fun x => ?_
    have h1 : H.affineCover.f x ≫ Ext E.symm' (𝟙 H) = Φ E.symm' (H.affineCover.f x) :=
      (f_Ext E.symm' (𝟙 H) x).trans (congrArg (Φ E.symm') (Category.comp_id _))
    have h2 : Φ E.symm' (H.affineCover.f x) ≫ Ext E (𝟙 G) =
        Φ E (Φ E.symm' (H.affineCover.f x)) :=
      (comp_Ext E (𝟙 G) (Φ E.symm' (H.affineCover.f x))).trans
        (congrArg (Φ E) (Category.comp_id _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Ext E (𝟙 G)) h1).trans
      (h2.trans ((Φ_Φ_symm E _).trans (Category.comp_id _).symm)))

theorem isoOfPtsIso_hom_comp (E : PtsIso g h) : (isoOfPtsIso E).hom ≫ h = g :=
  (Ext_comp E (𝟙 G)).trans (Category.id_comp g)

end KLOS.MordellWeil.Weak.Spreading.E2d

end
