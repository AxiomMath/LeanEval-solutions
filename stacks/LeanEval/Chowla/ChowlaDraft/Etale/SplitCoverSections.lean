module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sheaves of modules on a split double cover

If `g : Y ⟶ X` has two open-immersion sections `i₁ i₂` with `Y = i₁(X) ⊔ i₂(X)` then the direct
image `g_* S` of a sheaf of modules `S` on `Y` is `i₁⁻¹ S ⊞ i₂⁻¹ S`: the restriction of sections
along the sections `U ⟶ U ×_X Y` of the base change.  Applied to `S = g⁻¹ T` this gives
`g_* g⁻¹ T ≅ T ⊞ T`, the adjunction unit being the diagonal.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Etale Opposite

universe u r

namespace Stacks.EtaleCohomology

section

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (i : X ⟶ Y) [IsOpenImmersion i] (hi : i ≫ g = 𝟙 X)

/-- The section `U ⟶ U ×_X Y` of the base change induced by a section `i` of `g`, as a natural
transformation of functors of small étale sites. -/
def splitSectionNatTrans :
    Scheme.Etale.smallEtaleCompose i ⟶ smallEtaleBaseChange g where
  app W := MorphismProperty.Over.homMk (P := (@Etale : MorphismProperty Scheme.{u})) (Q := ⊤)
    (pullback.lift (𝟙 W.left) (W.hom ≫ i) (by simp [hi])) (pullback.lift_snd _ _ _) trivial
  naturality := by
    intro W W' f
    refine MorphismProperty.Over.Hom.ext ?_
    change f.left ≫ _ = _ ≫ _
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      erw [← Category.assoc, pullback.lift_fst]
      simp
    · erw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      erw [pullback.lift_snd, ← Category.assoc, MorphismProperty.Over.w f]
      rfl

/-- If `coprod.desc i₁ i₂` is an isomorphism the ranges of `i₁` and `i₂` are disjoint and cover. -/
lemma range_disjoint_and_cover {X Y : Scheme.{u}} (i₁ i₂ : X ⟶ Y) [IsIso (coprod.desc i₁ i₂)] :
    Disjoint (Set.range i₁) (Set.range i₂) ∧ Set.range i₁ ∪ Set.range i₂ = Set.univ := by
  have hd : Function.Injective (coprod.desc i₁ i₂) :=
    Function.LeftInverse.injective (g := inv (coprod.desc i₁ i₂)) fun x => by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl
  have e : ∀ (j : X ⟶ X ⨿ X) (i : X ⟶ Y), j ≫ coprod.desc i₁ i₂ = i →
      Set.range i = (coprod.desc i₁ i₂) '' Set.range j := by
    intro j i hji
    rw [← hji, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have e1 := e coprod.inl i₁ (coprod.inl_desc _ _)
  have e2 := e coprod.inr i₂ (coprod.inr_desc _ _)
  have hc := isCompl_range_inl_inr X X
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · exact (Set.disjoint_image_iff hd).2 hc.disjoint
  · have hs := hc.sup_eq_top
    replace hs : Set.range ⇑(coprod.inl : X ⟶ X ⨿ X) ∪ Set.range ⇑(coprod.inr : X ⟶ X ⨿ X) = Set.univ := hs
    rw [← Set.image_union, hs, Set.image_univ]
    exact Set.range_eq_univ.2 (Scheme.Hom.surjective _)

section Geometry

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (i : X ⟶ Y) [IsOpenImmersion i] (hi : i ≫ g = 𝟙 X)
  (U : X.Etale)

/-- Composing the section `U → U ×_X Y` with the first projection gives the identity. -/
@[simp] lemma splitSectionNatTrans_app_left_fst :
    ((splitSectionNatTrans g i hi).app U).left ≫ pullback.fst U.hom g = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- Composing the section `U → U ×_X Y` with the second projection gives the structure map composed with `i`. -/
@[simp] lemma splitSectionNatTrans_app_left_snd :
    ((splitSectionNatTrans g i hi).app U).left ≫ pullback.snd U.hom g = U.hom ≫ i :=
  pullback.lift_snd _ _ _

/-- The section `U → U ×_X Y` is a monomorphism. -/
instance : Mono ((splitSectionNatTrans g i hi).app U).left :=
  have : IsSplitMono ((splitSectionNatTrans g i hi).app U).left :=
    ⟨⟨pullback.fst U.hom g, splitSectionNatTrans_app_left_fst g i hi U⟩⟩
  inferInstance

/-- The section `U → U ×_X Y` is the pullback of the section `i` along the second projection. -/
lemma isPullback_splitSectionNatTrans_app_left :
    IsPullback ((splitSectionNatTrans g i hi).app U).left U.hom (pullback.snd U.hom g) i := by
  have hs : ∀ s : PullbackCone (pullback.snd U.hom g) i,
      (s.fst ≫ pullback.fst U.hom g) ≫ U.hom = s.snd := by
    intro s
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc, hi,
      Category.comp_id]
  refine IsPullback.of_isLimit' ⟨splitSectionNatTrans_app_left_snd g i hi U⟩
    (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ pullback.fst U.hom g) ?_ ?_ ?_)
  · intro s
    apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, splitSectionNatTrans_app_left_fst, Category.comp_id]; rfl
    · erw [Category.assoc, Category.assoc, splitSectionNatTrans_app_left_snd,
        ← Category.assoc (s.fst ≫ pullback.fst U.hom g), hs s, s.condition]
  · exact hs
  · intro s m h1 h2
    have := congrArg (· ≫ pullback.fst U.hom g) h1
    erw [Category.assoc, splitSectionNatTrans_app_left_fst, Category.comp_id] at this
    exact this

/-- The image of the section `U → U ×_X Y` is the preimage of the image of `i` under the second projection. -/
lemma range_splitSectionNatTrans_app_left :
    Set.range ((splitSectionNatTrans g i hi).app U).left =
      pullback.snd U.hom g ⁻¹' Set.range i := by
  have hP := isPullback_splitSectionNatTrans_app_left g i hi U
  rw [← hP.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 (Scheme.Hom.surjective _), Set.image_univ]
  exact Scheme.Pullback.range_fst _ _

end Geometry

section Sheaf

private lemma h1 {Y : Scheme.{u}} {Λ : Type r} [Ring Λ] (S : EtaleModules.{u, r} Λ Y) :
    Presheaf.IsSheaf Y.smallEtaleTopology (S.obj ⋙ forget (ModuleCat.{max (u + 1) r} Λ)) :=
  Presheaf.isSheaf_comp_of_isSheaf Y.smallEtaleTopology S.obj
        (forget (ModuleCat.{max (u + 1) r} Λ)) S.property

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type} (i : ι → (X ⟶ Y))
  [∀ k, IsOpenImmersion (i k)] (h : ∀ k, i k ≫ g = 𝟙 X)
  (hcov : ⋃ k, Set.range (i k) = Set.univ)
  (hdisj : Pairwise fun a b => Disjoint (Set.range (i a)) (Set.range (i b)))
  (Λ : Type r) [Ring Λ] (S : EtaleModules.{u, r} Λ Y) (U : X.Etale)

include hcov hdisj in
/-- **Sections over a split cover**: for a family `i` of open-immersion sections of `g` with
disjoint ranges covering `Y`, restriction along the sections `U ⟶ U ×_X Y` identifies
`S (U ×_X Y)` with the product of the `S (U)`. -/
theorem bijective_splitSections :
    Function.Bijective (fun s : (S.obj ⋙ forget _).obj (op ((smallEtaleBaseChange g).obj U)) =>
      fun k => (S.obj ⋙ forget _).map ((splitSectionNatTrans g (i k) (h k)).app U).op s) := by
  classical
  let P := S.obj ⋙ forget (ModuleCat.{max (u + 1) r} Λ)
  let A : ι → Y.Etale := fun k => (Scheme.Etale.smallEtaleCompose (i k)).obj U
  let π : ∀ k, A k ⟶ (smallEtaleBaseChange g).obj U := fun k => (splitSectionNatTrans g (i k) (h k)).app U
  have hP : Presieve.IsSheaf Y.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ P).1 (h1 S)
  have hcover : Sieve.ofArrows A π ∈ Y.smallEtaleTopology ((smallEtaleBaseChange g).obj U) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (pullback.snd U.hom g w))
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have h2 := range_splitSectionNatTrans_app_left g (i k) (h k) U
    have h3 : w ∈ Set.range (((splitSectionNatTrans g (i k) (h k)).app U).left) := by
      rw [h2]; exact hk
    exact h3
  have hsf := hP.isSheafFor _ hcover
  have hsub : ∀ Z : Y.Etale, IsEmpty Z.left → ∀ a b : P.obj (op Z), a = b := by
    intro Z hZ a b
    have := ModuleCat.subsingleton_of_isZero (isZero_etaleModule_sections_of_isEmpty Λ S Z hZ)
    exact Subsingleton.elim (α := S.obj.obj (op Z)) a b
  have hempty : ∀ a b, a ≠ b → ∀ (Z : Y.Etale) (x : Z ⟶ A a) (y : Z ⟶ A b),
      x ≫ π a = y ≫ π b → IsEmpty Z.left := by
    intro a b hab Z x y hxy
    have e : x.left ≫ U.hom ≫ i a = y.left ≫ U.hom ≫ i b := by
      have h5 : x.left ≫ (π a).left = y.left ≫ (π b).left := congrArg (·.left) hxy
      have := congrArg (· ≫ pullback.snd U.hom g) h5
      erw [Category.assoc, Category.assoc, splitSectionNatTrans_app_left_snd,
        splitSectionNatTrans_app_left_snd] at this
      exact this
    refine ⟨fun z => ?_⟩
    have e2 := congrArg (fun m => m z) e
    simp only [Scheme.Hom.comp_apply] at e2
    exact Set.disjoint_left.1 (hdisj hab) ⟨_, rfl⟩ ⟨_, e2.symm⟩
  have key := (Presieve.isSheafFor_arrows_iff P π).1 hsf
  have hcomp : ∀ s : P.obj (op ((smallEtaleBaseChange g).obj U)),
      Presieve.Arrows.Compatible P π (fun k => P.map (π k).op s) := by
    intro s a b Z x y hxy
    simp only [← Functor.map_comp_apply, ← op_comp, hxy]
  constructor
  · intro s s' hss
    obtain ⟨t, -, ht⟩ := key _ (hcomp s)
    exact (ht s fun k => rfl).trans (ht s' fun k => (congrFun hss k).symm).symm
  · intro x
    have hc : Presieve.Arrows.Compatible P π x := by
      intro a b Z u v huv
      by_cases hab : a = b
      · subst hab
        have : u = v := by
          refine MorphismProperty.Over.Hom.ext ?_
          have h4 : u.left ≫ (π a).left = v.left ≫ (π a).left := congrArg (·.left) huv
          exact (cancel_mono _).1 h4
        rw [this]
      · exact hsub Z (hempty a b hab Z u v huv) _ _
    obtain ⟨t, ht, -⟩ := key x hc
    exact ⟨t, funext ht⟩

end Sheaf

section ModuleBiprod

/-- A morphism `(u, v) : P ⟶ M ⊞ N` of modules is an isomorphism as soon as `p ↦ (u p, v p)` is
bijective. -/
lemma isIso_biprod_lift_of_bijective {R : Type*} [Ring R] {M N P : ModuleCat R}
    (f : P ⟶ M) (g : P ⟶ N) (hb : Function.Bijective fun p => (f p, g p)) :
    IsIso (biprod.lift f g) := by
  have e : biprod.lift f g = ModuleCat.ofHom (LinearMap.prod f.hom g.hom) ≫
      (ModuleCat.biprodIsoProd M N).inv := by
    apply biprod.hom_ext <;> (simp; ext x; rfl)
  rw [e]
  have : IsIso (ModuleCat.ofHom (LinearMap.prod f.hom g.hom)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  infer_instance

end ModuleBiprod

variable (Λ : Type r) [Ring Λ]

/-- Restriction of sections `g_* S ⟶ i⁻¹ S` along a section `i` of `g`. -/
def splitRestrictionMap (S : EtaleModules.{u, r} Λ Y) :
    (etaleModuleDirectImage.{u, r} Λ g).obj S ⟶ (etaleModuleRestriction.{u, r} Λ i).obj S :=
  ⟨Functor.whiskerRight (NatTrans.op (splitSectionNatTrans g i hi)) S.obj⟩

/-- Naturality of the restriction map `g_* S ⟶ i⁻¹ S` in the étale module `S`. -/
theorem splitRestrictionMap_naturality {S S' : EtaleModules.{u, r} Λ Y} (f : S ⟶ S') :
    (etaleModuleDirectImage.{u, r} Λ g).map f ≫ splitRestrictionMap g i hi Λ S' =
      splitRestrictionMap g i hi Λ S ≫ (etaleModuleRestriction.{u, r} Λ i).map f := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ?_))
  exact (f.hom.naturality _).symm

/-- Components of the counit of the restriction/direct-image adjunction are restriction maps of the sheaf along the unit of the base-change adjunction. -/
theorem counit_hom_app (S : EtaleModules.{u, r} Λ X) (V) :
    ((etaleModuleRestrictionDirectImageAdj.{u, r} Λ i).counit.app S).hom.app V =
      S.obj.map ((smallEtaleComposeBaseChangeAdj i).unit.app V.unop).op := by
  rfl


/-- The base-change functor on small étale sites acts on morphisms compatibly with the first projection. -/
theorem splitCover_baseChange_map_left_fst {A B : Scheme.{u}} (f : A ⟶ B) {W W' : B.Etale} (k : W ⟶ W') :
    ((Stacks.EtaleCohomology.smallEtaleBaseChange f).map k).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ k.left :=
  pullback.lift_fst _ _ _

/-- The base-change functor on small étale sites acts on morphisms compatibly with the second projection. -/
theorem splitCover_baseChange_map_left_snd {A B : Scheme.{u}} (f : A ⟶ B) {W W' : B.Etale} (k : W ⟶ W') :
    ((Stacks.EtaleCohomology.smallEtaleBaseChange f).map k).left ≫ pullback.snd _ _ =
      pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The composite of the unit of the base-change adjunction with the base change of the section `splitSectionNatTrans` is an isomorphism. -/
theorem isIso_unit_comp_map_sect (V : X.Etale) :
    IsIso ((smallEtaleComposeBaseChangeAdj i).unit.app V ≫
      (Stacks.EtaleCohomology.smallEtaleBaseChange i).map ((splitSectionNatTrans g i hi).app V)) := by
  set m := (smallEtaleComposeBaseChangeAdj i).unit.app V ≫
      (Stacks.EtaleCohomology.smallEtaleBaseChange i).map ((splitSectionNatTrans g i hi).app V)
  have hu : ((smallEtaleComposeBaseChangeAdj i).unit.app V).left =
      pullback.lift (𝟙 V.left) V.hom (by simp) := by
    rfl
  have hm1 : m.left ≫ pullback.fst _ _ = pullback.lift (𝟙 V.left) (V.hom ≫ i) (by simp [hi]) := by
    simp only [m]
    erw [MorphismProperty.Comma.comp_left, Category.assoc]
    erw [hu, splitCover_baseChange_map_left_fst]
    erw [← Category.assoc, pullback.lift_fst, Category.id_comp]
    rfl
  have hm2 : m.left ≫ pullback.snd _ _ = V.hom := by
    simp only [m]
    erw [MorphismProperty.Comma.comp_left, Category.assoc]
    erw [hu, splitCover_baseChange_map_left_snd]
    exact pullback.lift_snd _ _ _
  let inv : ((Stacks.EtaleCohomology.smallEtaleBaseChange i).obj
      ((Stacks.EtaleCohomology.smallEtaleBaseChange g).obj V)).left ⟶ V.left :=
    pullback.fst _ _ ≫ pullback.fst _ _
  have cond1 : pullback.fst ((Stacks.EtaleCohomology.smallEtaleBaseChange g).obj V).hom i ≫
      pullback.snd V.hom g = pullback.snd _ i ≫ i :=
    pullback.condition (f := ((Stacks.EtaleCohomology.smallEtaleBaseChange g).obj V).hom) (g := i)
  have cond2 : pullback.fst V.hom g ≫ V.hom = pullback.snd V.hom g ≫ g :=
    pullback.condition
  have hw : inv ≫ V.hom = ((Stacks.EtaleCohomology.smallEtaleBaseChange i).obj
      ((Stacks.EtaleCohomology.smallEtaleBaseChange g).obj V)).hom := by
    change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ V.hom = pullback.snd _ _
    erw [Category.assoc, cond2, ← Category.assoc, cond1, Category.assoc, hi, Category.comp_id]
    rfl
  refine ⟨MorphismProperty.Over.homMk (P := (@Etale : MorphismProperty Scheme.{u})) (Q := ⊤) inv
    hw trivial, ?_, ?_⟩
  · refine MorphismProperty.Over.Hom.ext ?_
    change m.left ≫ inv = 𝟙 _
    simp only [inv]
    erw [← Category.assoc, hm1, pullback.lift_fst]
    try rfl
  · refine MorphismProperty.Over.Hom.ext ?_
    change inv ≫ m.left = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, hm1]
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.lift_fst, Category.comp_id]
        try rfl
      · erw [Category.assoc, pullback.lift_snd, ← Category.assoc, hw, Category.id_comp, cond1]
        try rfl
    · erw [Category.assoc, hm2, Category.id_comp]
      exact hw

/-- The composite `ρ_{i_* S} ≫ ε_S : g_* i_* S ⟶ S`. -/
theorem isIso_splitRestrictionMap_comp_counit (S : EtaleModules.{u, r} Λ X) :
    IsIso (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫
      (etaleModuleRestrictionDirectImageAdj.{u, r} Λ i).counit.app S) := by
  refine (isIso_iff_of_reflects_iso _ (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ))).1 ?_
  change IsIso (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫
      (etaleModuleRestrictionDirectImageAdj.{u, r} Λ i).counit.app S).hom
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V => ?_
  have h : ((splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫
      (etaleModuleRestrictionDirectImageAdj.{u, r} Λ i).counit.app S).hom).app V =
      S.obj.map ((smallEtaleComposeBaseChangeAdj i).unit.app V.unop ≫
        (Stacks.EtaleCohomology.smallEtaleBaseChange i).map
          ((splitSectionNatTrans g i hi).app V.unop)).op := by
    rw [op_comp, Functor.map_comp]
    exact congrArg (fun t => _ ≫ t) (counit_hom_app (i := i) Λ S V) |>.trans rfl
  rw [h]
  haveI := isIso_unit_comp_map_sect g i hi V.unop
  haveI : IsIso ((((smallEtaleComposeBaseChangeAdj i).unit.app V.unop ≫
        (Stacks.EtaleCohomology.smallEtaleBaseChange i).map
          ((splitSectionNatTrans g i hi).app V.unop))).op) := inferInstance
  exact Functor.map_isIso S.obj _

/-- The adjunction unit followed by restriction of sections along a section `i` of `g` is an
isomorphism `T ≅ i⁻¹ g⁻¹ T`.  Proof: precomposition with it corresponds, under
`g⁻¹ ⊣ g_*` and `i⁻¹ ⊣ i_*`, to postcomposition with `ρ_{i_* S} ≫ ε_S : g_* i_* S ⟶ S`, which is
an isomorphism being restriction along an isomorphism of the small étale site. -/
theorem isIso_unit_comp_splitRestrictionMap_of_section (T : EtaleModules.{u, r} Λ X) :
    IsIso ((etaleModuleInverseImageAdj.{u, r} Λ g).unit.app T ≫
      splitRestrictionMap g i hi Λ ((etaleModuleInverseImage.{u, r} Λ g).obj T)) := by
  set adj1 := etaleModuleInverseImageAdj.{u, r} Λ g
  set adj2 := etaleModuleRestrictionDirectImageAdj.{u, r} Λ i
  set c := adj1.unit.app T ≫ splitRestrictionMap g i hi Λ ((etaleModuleInverseImage.{u, r} Λ g).obj T)
  refine isIso_of_coyoneda_map_bijective c fun S => ?_
  have key : ∀ f : (etaleModuleRestriction.{u, r} Λ i).obj ((etaleModuleInverseImage.{u, r} Λ g).obj T) ⟶ S,
      c ≫ f = adj1.homEquiv _ _ (adj2.homEquiv _ _ f) ≫
        (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫ adj2.counit.app S) := by
    intro f
    have hf : f = (etaleModuleRestriction.{u, r} Λ i).map (adj2.homEquiv _ _ f) ≫ adj2.counit.app S := by
      conv_lhs => rw [← (adj2.homEquiv _ _).symm_apply_apply f]
      rw [Adjunction.homEquiv_counit]
    conv_lhs => rw [hf]
    simp only [c, Adjunction.homEquiv_unit, Category.assoc]
    rw [← Category.assoc (splitRestrictionMap _ _ _ _ _), ← splitRestrictionMap_naturality]
    simp
  have hiso : IsIso (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫ adj2.counit.app S) :=
    isIso_splitRestrictionMap_comp_counit g i hi Λ S
  have hb : Function.Bijective (fun f : (etaleModuleRestriction.{u, r} Λ i).obj ((etaleModuleInverseImage.{u, r} Λ g).obj T) ⟶ S => c ≫ f) := by
    have : (fun f : (etaleModuleRestriction.{u, r} Λ i).obj ((etaleModuleInverseImage.{u, r} Λ g).obj T) ⟶ S => c ≫ f) =
      (fun k => k ≫ (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫ adj2.counit.app S)) ∘
        (adj1.homEquiv _ _) ∘ (adj2.homEquiv _ _) := by
      funext f; exact key f
    rw [this]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp (Equiv.bijective _) (Equiv.bijective _))
    exact ⟨fun a b h => (cancel_mono _).1 h, fun b => ⟨b ≫ inv (splitRestrictionMap g i hi Λ ((etaleModuleDirectImage.{u, r} Λ i).obj S) ≫ adj2.counit.app S), by simp⟩⟩
  exact hb

end

section

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (i₁ i₂ : X ⟶ Y) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
  (h₁ : i₁ ≫ g = 𝟙 X) (h₂ : i₂ ≫ g = 𝟙 X) [IsIso (Limits.coprod.desc i₁ i₂)]
  (Λ : Type r) [Ring Λ]

/-- **Direct image along a split cover** is the sum of the restrictions to the two sections:
`g_* S ≅ i₁⁻¹ S ⊞ i₂⁻¹ S`, by restriction of sections. -/
theorem isIso_splitRestrictionMap_biprod_lift (S : EtaleModules.{u, r} Λ Y) :
    IsIso (Limits.biprod.lift (splitRestrictionMap g i₁ h₁ Λ S) (splitRestrictionMap g i₂ h₂ Λ S)) := by
  classical
  obtain ⟨hdisj12, hcov12⟩ := range_disjoint_and_cover i₁ i₂
  let ii : Bool → (X ⟶ Y) := fun b => bif b then i₁ else i₂
  have hii : ∀ b, ii b ≫ g = 𝟙 X := fun b => by cases b <;> assumption
  have : ∀ b, IsOpenImmersion (ii b) := fun b => by cases b <;> (dsimp only [ii]; assumption)
  have hcov : ⋃ k, Set.range (ii k) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ Set.range i₁ ∪ Set.range i₂ := hcov12 ▸ Set.mem_univ y
    rcases hy with hy | hy
    · exact Set.mem_iUnion.2 ⟨true, hy⟩
    · exact Set.mem_iUnion.2 ⟨false, hy⟩
  have hdisj : Pairwise fun a b => Disjoint (Set.range (ii a)) (Set.range (ii b)) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hdisj12.symm
    · exact hdisj12
    · exact (hab rfl).elim
  suffices H : ∀ U, IsIso (((sheafToPresheaf X.smallEtaleTopology
      (ModuleCat.{max (u + 1) r} Λ)).map
      (biprod.lift (splitRestrictionMap g i₁ h₁ Λ S) (splitRestrictionMap g i₂ h₂ Λ S))).app U) from
    have := fun U => H U
    have : IsIso ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).map
      (biprod.lift (splitRestrictionMap g i₁ h₁ Λ S) (splitRestrictionMap g i₂ h₂ Λ S))) :=
      NatIso.isIso_of_isIso_app _
    isIso_of_reflects_iso _ (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ))
  intro U
  have hbij := bijective_splitSections g ii hii hcov hdisj Λ S U.unop
  let F : EtaleModules.{u, r} Λ X ⥤ ModuleCat.{max (u + 1) r} Λ :=
    sheafToPresheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ) ⋙ (evaluation _ _).obj U
  change IsIso (F.map (biprod.lift (splitRestrictionMap g i₁ h₁ Λ S)
    (splitRestrictionMap g i₂ h₂ Λ S)))
  have hb : Function.Bijective fun p : S.obj.obj (op ((smallEtaleBaseChange g).obj U.unop)) =>
      ((F.map (splitRestrictionMap g i₁ h₁ Λ S)) p, (F.map (splitRestrictionMap g i₂ h₂ Λ S)) p) := by
    constructor
    · intro p q hpq
      apply hbij.1
      funext k
      cases k
      · exact congrArg Prod.snd hpq
      · exact congrArg Prod.fst hpq
    · rintro ⟨x, y⟩
      obtain ⟨p, hp⟩ := hbij.2 (fun k => by cases k; exacts [y, x])
      exact ⟨p, Prod.ext (congrFun hp true) (congrFun hp false)⟩
  have hc : IsIso (biprod.lift (F.map (splitRestrictionMap g i₁ h₁ Λ S))
      (F.map (splitRestrictionMap g i₂ h₂ Λ S))) :=
    isIso_biprod_lift_of_bijective _ _ hb
  have e : F.map (biprod.lift (splitRestrictionMap g i₁ h₁ Λ S)
      (splitRestrictionMap g i₂ h₂ Λ S)) ≫ F.biprodComparison _ _ =
      biprod.lift (F.map (splitRestrictionMap g i₁ h₁ Λ S))
        (F.map (splitRestrictionMap g i₂ h₂ Λ S)) := by
    apply biprod.hom_ext <;> simp [Functor.biprodComparison_fst, Functor.biprodComparison_snd, ← F.map_comp]
  have : F.Additive := inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have : PreservesBinaryBiproduct ((etaleModuleRestriction.{u, r} Λ i₁).obj S) ((etaleModuleRestriction.{u, r} Λ i₂).obj S) F := PreservesBinaryBiproducts.preserves
  have : IsIso (F.biprodComparison ((etaleModuleRestriction.{u, r} Λ i₁).obj S) ((etaleModuleRestriction.{u, r} Λ i₂).obj S)) :=
    (F.mapBiprod ((etaleModuleRestriction.{u, r} Λ i₁).obj S) ((etaleModuleRestriction.{u, r} Λ i₂).obj S)).isIso_hom
  exact IsIso.of_isIso_fac_right e

/-- The adjunction unit `T ⟶ g_* g⁻¹ T` followed by restriction of sections along a section `i`
of the cover is an isomorphism `T ≅ i⁻¹ g⁻¹ T`. -/
theorem isIso_unit_comp_splitRestrictionMap (T : EtaleModules.{u, r} Λ X) :
    IsIso ((etaleModuleInverseImageAdj.{u, r} Λ g).unit.app T ≫
      splitRestrictionMap g i₁ h₁ Λ ((etaleModuleInverseImage.{u, r} Λ g).obj T)) :=
  isIso_unit_comp_splitRestrictionMap_of_section g i₁ h₁ Λ T

end


end Stacks.EtaleCohomology

end
