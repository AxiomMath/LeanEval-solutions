module

public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.Descent.ModuleFiniteness
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartRespectsIso
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemePointsAffineHom

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-!
# From a Hilbert family over a scheme chart to an ideal sheaf on `X ×_K W`

Let `g : Ut ⟶ UK` and `h : Uw ⟶ UK` be morphisms of the big fppf site, `T = (Uw, yoneda h)` the
corresponding scheme over `schemeSpace UK`, and `z` a family of the Hilbert functor of
`schemeSpaceMap g` over `T` (a closed subspace of `X_T`, flat and finitely presented over `T`).
Then `z` is a closed subscheme of the scheme `Ut ×_{UK} Uw`, flat and locally of finite
presentation over `Uw`, and it is compatible with arbitrary points `(c, a)` of `X_T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

open AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

/-- The scheme `Uw` over `schemeSpace UK` given by `h`. -/
abbrev chartOf {UK Uw : BigFppfOver B S hS} (h : Uw ⟶ UK) :
    SchemesOverPresheaf B S hS (schemeSpace UK) :=
  CostructuredArrow.mk (Y := Uw) (yoneda.map h)

/-- The point `(c, a)` of `X_T = X ×_{Y} T`, as a map out of `yoneda U'`. -/
def basePoint {UK Ut Uw U' : BigFppfOver B S hS} (g : Ut ⟶ UK) (h : Uw ⟶ UK) (c : U' ⟶ Ut)
    (a : U' ⟶ Uw) (hca : c ≫ g = a ≫ h) :
    yoneda.obj U' ⟶ schemeBaseChange (schemeSpaceMap g) (chartOf h) :=
  pullback.lift (f := (schemeSpaceMap g).hom) (g := (chartOf h).hom) (yoneda.map c)
    (yoneda.map a) (by
      change yoneda.map c ≫ yoneda.map g = yoneda.map a ≫ yoneda.map h
      rw [← Functor.map_comp, ← Functor.map_comp, hca])

/-- The morphisms of the site whose underlying morphism of schemes is étale are multiplicative. -/
theorem inverseImage_etale_isMultiplicative' :
    MorphismProperty.IsMultiplicative
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) where
  id_mem X := by
    show Etale ((BigFppfOver.toScheme B S hS).map (𝟙 X))
    rw [(BigFppfOver.toScheme B S hS).map_id]
    infer_instance
  comp_mem f g hf hg := by
    change Etale ((BigFppfOver.toScheme B S hS).map f) at hf
    change Etale ((BigFppfOver.toScheme B S hS).map g) at hg
    show Etale ((BigFppfOver.toScheme B S hS).map (f ≫ g))
    rw [Functor.map_comp]
    exact Etale.etale_comp _ _

/-- Local finite presentation of a morphism of schemes of the site, read off from that of the
induced morphism of representable presheaves. -/
theorem lfp_of_isLocallyOfFinitePresentation_yoneda (U V : BigFppfOver B S hS) (g : U ⟶ V)
    (hg : Space.IsLocallyOfFinitePresentation B S hS (yoneda.map g)) :
    LocallyOfFinitePresentation ((𝒯).map g) := by
  let E : MorphismProperty (BigFppfOver B S hS) :=
    MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)
  let : MorphismProperty.IsMultiplicative E := inverseImage_etale_isMultiplicative' (B := B) (S := S) (hS := hS)
  let : MorphismProperty.RespectsIso E :=
    MorphismProperty.RespectsIso.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)
  let : MorphismProperty.IsMultiplicative E.presheaf :=
    MorphismProperty.relative_isMultiplicative E
  have hid (W : BigFppfOver B S hS) : E.presheaf (yoneda.map (𝟙 W)) := by
    simpa using (show E.presheaf (𝟙 (yoneda.obj W)) from MorphismProperty.id_mem _ _)
  exact hg U V (yoneda.map (𝟙 U)) (yoneda.map (𝟙 V)) g (hid U) (hid V) (by simp)

/-- **Bridge.** A Hilbert family over a scheme chart is a closed subscheme of `Ut ×_{UK} Uw`,
flat and locally of finite presentation over `Uw`, whose functor of points is `z.Z`. -/
theorem exists_idealSheaf_of_hilbertFamily {UK Ut Uw : BigFppfOver B S hS} (g : Ut ⟶ UK)
    (h : Uw ⟶ UK) (z : HilbertFamily (schemeSpaceMap g) (chartOf h)) :
    ∃ Zid : (pullback ((𝒯).map g) ((𝒯).map h)).IdealSheafData,
      Flat (Zid.subschemeι ≫ pullback.snd ((𝒯).map g) ((𝒯).map h)) ∧
      LocallyOfFinitePresentation (Zid.subschemeι ≫ pullback.snd ((𝒯).map g) ((𝒯).map h)) ∧
      ∀ (U' : BigFppfOver B S hS) (c : U' ⟶ Ut) (a : U' ⟶ Uw) (hca : c ≫ g = a ≫ h),
        (basePoint g h c a hca).app (Opposite.op U') (𝟙 U') ∈ z.Z.obj (Opposite.op U') ↔
          ∃ l : (𝒯).obj U' ⟶ Zid.subscheme,
            l ≫ Zid.subschemeι = pullback.lift ((𝒯).map c) ((𝒯).map a)
              (by rw [← Functor.map_comp, ← Functor.map_comp, hca]) := by
  classical
  let b : yoneda.obj (pullback g h) ⟶ schemeBaseChange (schemeSpaceMap g) (chartOf h) :=
    basePoint g h (pullback.fst g h) (pullback.snd g h) pullback.condition
  have hb : IsIso b := by
    have hpb := (IsPullback.of_hasPullback g h).map (yoneda : BigFppfOver B S hS ⥤ _)
    have : b = hpb.isoPullback.hom := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans hpb.isoPullback_hom_fst.symm
      · exact (pullback.lift_snd _ _ _).trans hpb.isoPullback_hom_snd.symm
    rw [this]
    exact Iso.isIso_hom _
  have hZ := z.closed.2
  let ρ : _ ⟶ (pullback g h) := hZ.rep.snd b
  have hsq : IsPullback (hZ.rep.fst b) (yoneda.map ρ) z.Z.ι b := hZ.rep.isPullback b
  have hφ : IsIso (hZ.rep.fst b) := hsq.isIso_fst_of_isIso
  have hbsnd : b ≫ pullback.snd (schemeSpaceMap g).hom (chartOf h).hom =
      yoneda.map (pullback.snd g h) := pullback.lift_snd _ _ _
  have hcomp : hZ.rep.fst b ≫ z.Z.ι ≫ pullback.snd (schemeSpaceMap g).hom (chartOf h).hom =
      yoneda.map (ρ ≫ pullback.snd g h) := by
    rw [← Category.assoc, hsq.w, Category.assoc, hbsnd, Functor.map_comp]
  have hflat : Space.IsFlat B S hS (yoneda.map (ρ ≫ pullback.snd g h)) := by
    have hR := Space.holdsOnEveryEtaleChart_respectsIso_presheaf B S hS
      (@Flat.{u} : MorphismProperty Scheme.{u})
    rw [← hcomp]
    exact hR.precomp _ (hZ.rep.fst b) _ z.flat
  have hlfp : Space.IsLocallyOfFinitePresentation B S hS (yoneda.map (ρ ≫ pullback.snd g h)) := by
    have hR := Space.holdsOnEveryEtaleChart_respectsIso_presheaf B S hS
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    rw [← hcomp]
    exact hR.precomp _ (hZ.rep.fst b) _ z.finitePresentation.1
  have hflat' : Flat ((𝒯).map (ρ ≫ pullback.snd g h)) := Space.flat_of_isFlat_yoneda B S hS _ _ _ hflat
  have hlfp' : LocallyOfFinitePresentation ((𝒯).map (ρ ≫ pullback.snd g h)) :=
    lfp_of_isLocallyOfFinitePresentation_yoneda _ _ _ hlfp
  have hρ : IsClosedImmersion ((𝒯).map ρ) := hZ.property_snd b
  let e : (𝒯).obj (pullback g h) ≅ pullback ((𝒯).map g) ((𝒯).map h) := PreservesPullback.iso (𝒯) g h
  have he : e.hom ≫ pullback.snd ((𝒯).map g) ((𝒯).map h) = (𝒯).map (pullback.snd g h) :=
    PreservesPullback.iso_hom_snd (𝒯) g h
  let m : (𝒯).obj _ ⟶ pullback ((𝒯).map g) ((𝒯).map h) := (𝒯).map ρ ≫ e.hom
  have hm : IsClosedImmersion m := inferInstance
  have hmeq : (asIso m.toImage).hom ≫ m.ker.subschemeι = m := Scheme.Hom.toImage_imageι m
  have hker : m.ker.subschemeι = inv m.toImage ≫ m :=
    (IsIso.eq_inv_comp m.toImage).2 (by simpa using hmeq)
  have hsnd : m.ker.subschemeι ≫ pullback.snd ((𝒯).map g) ((𝒯).map h) =
      inv m.toImage ≫ (𝒯).map (ρ ≫ pullback.snd g h) := by
    rw [hker, Category.assoc, Functor.map_comp, ← he]
    simp [m]
  refine ⟨m.ker, ?_, ?_, ?_⟩
  · rw [hsnd]; infer_instance
  · rw [hsnd]; infer_instance
  · intro U' c a hca
    let lam : U' ⟶ (pullback g h) := pullback.lift c a hca
    have hbfst : b ≫ pullback.fst (schemeSpaceMap g).hom (chartOf h).hom =
        yoneda.map (pullback.fst g h) := pullback.lift_fst _ _ _
    have hq : basePoint g h c a hca = yoneda.map lam ≫ b := by
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        rw [Category.assoc, hbfst]
        exact (congrArg yoneda.map (pullback.lift_fst c a hca).symm).trans
          (yoneda.map_comp _ _)
      · refine (pullback.lift_snd _ _ _).trans ?_
        rw [Category.assoc, hbsnd]
        exact (congrArg yoneda.map (pullback.lift_snd c a hca).symm).trans
          (yoneda.map_comp _ _)
    -- Step A: membership in `Z` is a lift through `R ⟶ (pullback g h)`
    have hA : (basePoint g h c a hca).app (Opposite.op U') (𝟙 U') ∈ z.Z.obj (Opposite.op U') ↔
        ∃ l' : U' ⟶ _, l' ≫ ρ = lam := by
      rw [hq]
      constructor
      · intro hmem
        let θ : yoneda.obj U' ⟶ z.Z.toFunctor :=
          yonedaEquiv.symm (⟨_, hmem⟩ : z.Z.toFunctor.obj (Opposite.op U'))
        have hθ : θ ≫ z.Z.ι = yoneda.map lam ≫ b := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp]
          simp [θ, yonedaEquiv]
          all_goals (rfl)
        obtain ⟨s, -, hs⟩ := hsq.exists_lift θ (yoneda.map lam) hθ
        obtain ⟨l', rfl⟩ := Functor.map_surjective yoneda s
        exact ⟨l', yoneda.map_injective hs⟩
      · rintro ⟨l', hl'⟩
        have hθ : (yoneda.map l' ≫ hZ.rep.fst b) ≫ z.Z.ι = yoneda.map lam ≫ b := by
          rw [Category.assoc, hsq.w, ← Category.assoc, ← Functor.map_comp, hl']
        rw [← hθ]
        exact ((yoneda.map l' ≫ hZ.rep.fst b).app _ (𝟙 U')).2
    -- Step B: lifts to `R` are lifts to the subscheme
    have hB : (∃ l' : U' ⟶ _, l' ≫ ρ = lam) ↔
        ∃ l : (𝒯).obj U' ⟶ m.ker.subscheme, l ≫ m.ker.subschemeι =
          pullback.lift ((𝒯).map c) ((𝒯).map a)
            (by rw [← Functor.map_comp, ← Functor.map_comp, hca]) := by
      have hlam : pullback.lift ((𝒯).map c) ((𝒯).map a)
            (by rw [← Functor.map_comp, ← Functor.map_comp, hca]) = (𝒯).map lam ≫ e.hom := by
        apply pullback.hom_ext
        · rw [Category.assoc, PreservesPullback.iso_hom_fst, pullback.lift_fst, ← Functor.map_comp]
          exact congrArg _ (pullback.lift_fst c a hca).symm
        · rw [Category.assoc, he, pullback.lift_snd, ← Functor.map_comp]
          exact congrArg _ (pullback.lift_snd c a hca).symm
      rw [hlam]
      constructor
      · rintro ⟨l', hl'⟩
        refine ⟨(𝒯).map l' ≫ m.toImage, ?_⟩
        rw [hker, Category.assoc, IsIso.hom_inv_id_assoc, ← hl', Functor.map_comp, Category.assoc]
      · rintro ⟨l, hl⟩
        have h1 : (l ≫ inv m.toImage) ≫ (𝒯).map ρ = (𝒯).map lam := by
          apply (cancel_mono e.hom).1
          rw [Category.assoc, Category.assoc]
          have : (𝒯).map ρ ≫ e.hom = m := rfl
          rw [this, ← hl, hker]
        have hv : (l ≫ inv m.toImage) ≫ B.inclusion.map (hZ.rep.pullback b).hom =
            B.inclusion.map U'.hom := by
          have e1 : B.inclusion.map (hZ.rep.pullback b).hom =
              (𝒯).map ρ ≫ B.inclusion.map (pullback g h).hom := by
            have := Over.w ρ
            rw [← this, Functor.map_comp]; rfl
          have e2 : B.inclusion.map U'.hom =
              (𝒯).map lam ≫ B.inclusion.map (pullback g h).hom := by
            have := Over.w lam
            rw [← this, Functor.map_comp]; rfl
          rw [e1, e2, ← h1]
          simp only [Category.assoc]
        refine ⟨BigFppfOver.homOfCompEq B S hS (l ≫ inv m.toImage) hv, ?_⟩
        apply (𝒯).map_injective
        rw [Functor.map_comp, BigFppfOver.toScheme_map_homOfCompEq]
        exact h1
    exact hA.trans hB
