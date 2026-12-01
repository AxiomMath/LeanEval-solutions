module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P1: sections of `X₀ ×_{k₁} K` come from a finitely generated stage

For `X₀` quasi-compact and quasi-separated over a field `k₁` and `K/k₁`, the scheme
`X₀ ×_{k₁} Spec K` is the limit of the cofiltered system `X₀ ×_{k₁} Spec k₂` over the finitely
generated intermediate fields `k₂`, with affine transition maps; Mathlib's
`exists_appTop_π_eq_of_isLimit` and `exists_app_map_eq_map_of_isLimit` give existence and
uniqueness of spreading of global sections.

`bc` and `bcTower` are verbatim the definitions of `GlueB4Line.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Glue

section Defs

variable {k₁ : Type u} [Field k₁]

/-- `X₀ ×_{k₁} Spec K`. -/
abbrev bc (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (K : Type u) [Field K]
    [Algebra k₁ K] : Scheme.{u} :=
  pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ K)))

/-- the projection `X₀ ×_{k₁} K ⟶ X₀ ×_{k₁} k₂` for `k₁ ⊆ k₂ ⊆ K`. -/
def bcTower (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (k₂ K : Type u) [Field k₂]
    [Field K] [Algebra k₁ k₂] [Algebra k₁ K] [Algebra k₂ K] [IsScalarTower k₁ k₂ K] :
    bc X₀ f₀ K ⟶ bc X₀ f₀ k₂ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k₂ K)))
    (by
      rw [Category.assoc, ← Spec.map_comp, pullback.condition]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun x => (IsScalarTower.algebraMap_apply k₁ k₂ K x)))

/-- the projection `X₀ ×_{k₁} k₃ ⟶ X₀ ×_{k₁} k₂` attached to `σ : k₂ →ₐ[k₁] k₃`. -/
def bcMap (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) {k₂ k₃ : Type u} [Field k₂]
    [Field k₃] [Algebra k₁ k₂] [Algebra k₁ k₃] (σ : k₂ →ₐ[k₁] k₃) :
    bc X₀ f₀ k₃ ⟶ bc X₀ f₀ k₂ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (by
      rw [Category.assoc, ← Spec.map_comp, pullback.condition]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun x => (σ.commutes x).symm))

@[reassoc (attr := simp)]
theorem bcMap_fst (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) {k₂ k₃ : Type u}
    [Field k₂] [Field k₃] [Algebra k₁ k₂] [Algebra k₁ k₃] (σ : k₂ →ₐ[k₁] k₃) :
    bcMap X₀ f₀ σ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcMap_snd (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) {k₂ k₃ : Type u}
    [Field k₂] [Field k₃] [Algebra k₁ k₂] [Algebra k₁ k₃] (σ : k₂ →ₐ[k₁] k₃) :
    bcMap X₀ f₀ σ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem bcTower_fst (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (k₂ K : Type u)
    [Field k₂] [Field K] [Algebra k₁ k₂] [Algebra k₁ K] [Algebra k₂ K] [IsScalarTower k₁ k₂ K] :
    bcTower X₀ f₀ k₂ K ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcTower_snd (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (k₂ K : Type u)
    [Field k₂] [Field K] [Algebra k₁ k₂] [Algebra k₁ K] [Algebra k₂ K] [IsScalarTower k₁ k₂ K] :
    bcTower X₀ f₀ k₂ K ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k₂ K)) := pullback.lift_snd _ _ _

theorem bcMap_id (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (k₂ : Type u) [Field k₂]
    [Algebra k₁ k₂] : bcMap X₀ f₀ (AlgHom.id k₁ k₂) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

theorem bcMap_comp (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) {k₂ k₃ k₄ : Type u}
    [Field k₂] [Field k₃] [Field k₄] [Algebra k₁ k₂] [Algebra k₁ k₃] [Algebra k₁ k₄]
    (σ : k₂ →ₐ[k₁] k₃) (τ : k₃ →ₐ[k₁] k₄) :
    bcMap X₀ f₀ (τ.comp σ) = bcMap X₀ f₀ τ ≫ bcMap X₀ f₀ σ := by
  apply pullback.hom_ext <;> simp [← Spec.map_comp]
  · rfl

theorem bcMap_bcTower (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)) (k₂ k₃ K : Type u)
    [Field k₂] [Field k₃] [Field K] [Algebra k₁ k₂] [Algebra k₁ k₃] [Algebra k₁ K]
    [Algebra k₂ K] [Algebra k₃ K] [IsScalarTower k₁ k₂ K] [IsScalarTower k₁ k₃ K]
    (σ : k₂ →ₐ[k₁] k₃) (hσ : (algebraMap k₃ K).comp σ.toRingHom = algebraMap k₂ K) :
    bcTower X₀ f₀ k₃ K ≫ bcMap X₀ f₀ σ = bcTower X₀ f₀ k₂ K := by
  apply pullback.hom_ext <;> simp [← Spec.map_comp]
  · rw [← hσ]; rfl

end Defs

section Colimit

variable (k₁ K : Type u) [Field k₁] [Field K] [Algebra k₁ K]

/-- finitely generated intermediate fields of `K/k₁`, as a poset. -/
abbrev FGIF := {L : IntermediateField k₁ K // L.FG}

instance : IsDirected (FGIF k₁ K) (· ≤ ·) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, IntermediateField.fg_sup S.2 T.2⟩, (le_sup_left : S.1 ≤ S.1 ⊔ T.1),
    (le_sup_right : T.1 ≤ S.1 ⊔ T.1)⟩⟩

instance : Nonempty (FGIF k₁ K) := ⟨⟨⊥, IntermediateField.fg_bot⟩⟩

/-- `L ↦ L` as a diagram of rings. -/
def fieldFun : FGIF k₁ K ⥤ CommRingCat.{u} where
  obj L := CommRingCat.of L.1
  map {L M} h := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h)).toRingHom
  map_id L := by
    apply CommRingCat.hom_ext
    ext x; rfl
  map_comp {L M N} f g := by
    apply CommRingCat.hom_ext
    ext x; rfl

/-- the cocone `L → K`. -/
def fieldCocone : Cocone (fieldFun k₁ K) where
  pt := CommRingCat.of K
  ι :=
  { app := fun L => CommRingCat.ofHom L.1.val.toRingHom
    naturality := fun {L M} h => by
      apply CommRingCat.hom_ext
      ext x; rfl }

/-- The cocone of finitely generated subextensions of `K / k₁` is a colimit cocone in `CommRingCat`: `K` is the filtered union of its finitely generated intermediate fields. -/
noncomputable def fieldCoconeIsColimit : IsColimit (fieldCocone k₁ K) := by
  haveI : PreservesColimitsOfShape (FGIF k₁ K) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FGIF k₁ K) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    change K at x
    have hx : (IntermediateField.adjoin k₁ {x}).FG := ⟨{x}, by simp⟩
    exact ⟨⟨_, hx⟩, ⟨x, IntermediateField.mem_adjoin_simple_self k₁ x⟩, rfl⟩
  · intro S T x y hxy
    let U : FGIF k₁ K := ⟨S.1 ⊔ T.1, IntermediateField.fg_sup S.2 T.2⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, homOfLE hSU, homOfLE hTU, ?_⟩
    apply Subtype.ext
    exact hxy

end Colimit

section Sch

variable (k₁ K : Type u) [Field k₁] [Field K] [Algebra k₁ K]

/-- `L ↦ Spec L`. -/
def specFun : (FGIF k₁ K)ᵒᵖ ⥤ Scheme.{u} := (fieldFun k₁ K).op ⋙ Scheme.Spec

/-- `Spec L ⟶ Spec k₁`. -/
def toBase (L : (FGIF k₁ K)ᵒᵖ) : (specFun k₁ K).obj L ⟶ Spec (CommRingCat.of k₁) :=
  Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1))

/-- The diagram `L ↦ Spec L` over `Spec k₁`. -/
def specOver : (FGIF k₁ K)ᵒᵖ ⥤ Over (Spec (CommRingCat.of k₁)) :=
  (specFun k₁ K).toOver _ (toBase k₁ K) (fun {i j} f => by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext
    ext x; rfl)

/-- The cone `Spec K ⟶ Spec L` over `Spec k₁`. -/
def specOverCone : Cone (specOver k₁ K) where
  pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k₁ K)))
  π :=
    { app := fun L => Over.homMk (Spec.map ((fieldCocone k₁ K).ι.app L.unop)) (by
        refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
        apply CommRingCat.hom_ext
        ext x; rfl)
      naturality := fun {i j} f => by
        ext
        refine (Category.id_comp _).trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
        exact ((fieldCocone k₁ K).w f.unop).symm }

attribute [local instance] IsCofiltered.isConnected in
/-- `Spec K` is the limit of the `Spec L` over `Spec k₁`. -/
def specOverConeIsLimit : IsLimit (specOverCone k₁ K) :=
  isLimitOfReflects (Over.forget _)
    (IsLimit.ofIsoLimit (isLimitOfPreserves Scheme.Spec (fieldCoconeIsColimit k₁ K).op)
      (Cone.ext (Iso.refl _) (fun i => by simp; rfl)))

end Sch

section Stage

variable {k₁ : Type u} [Field k₁] (K : Type u) [Field K] [Algebra k₁ K]
  (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))

/-- The stages `X₀ ×_{k₁} Spec L`, as a diagram. -/
def stageDiag : (FGIF k₁ K)ᵒᵖ ⥤ Scheme.{u} where
  obj L := bc X₀ f₀ L.unop.1
  map {L M} g := bcMap X₀ f₀ (IntermediateField.inclusion (leOfHom g.unop))
  map_id L := bcMap_id X₀ f₀ _
  map_comp {L M N} f g := by
    exact bcMap_comp X₀ f₀ (IntermediateField.inclusion (leOfHom g.unop))
      (IntermediateField.inclusion (leOfHom f.unop))

/-- the swapped stages `Spec L ×_{k₁} X₀`. -/
def stageDiag' : (FGIF k₁ K)ᵒᵖ ⥤ Scheme.{u} :=
  (specOver k₁ K ⋙ Over.pullback f₀) ⋙ Over.forget X₀

theorem stageDiag'_map_fst {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) :
    (stageDiag' K X₀ f₀).map g ≫ pullback.fst (toBase k₁ K M) f₀ =
      pullback.fst (toBase k₁ K L) f₀ ≫ (specFun k₁ K).map g :=
  pullback.lift_fst _ _ _

theorem stageDiag'_map_snd {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) :
    (stageDiag' K X₀ f₀).map g ≫ pullback.snd (toBase k₁ K M) f₀ =
      pullback.snd (toBase k₁ K L) f₀ :=
  pullback.lift_snd _ _ _

theorem stageDiag_map_fst {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) :
    (stageDiag K X₀ f₀).map g ≫ pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1))) =
      pullback.fst f₀ _ := bcMap_fst _ _ _

theorem stageDiag_map_snd {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) :
    (stageDiag K X₀ f₀).map g ≫ pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1))) =
      pullback.snd f₀ _ ≫ (specFun k₁ K).map g := bcMap_snd _ _ _

/-- The isomorphism between the two stage diagrams (pullbacks taken in the two orders), given at each stage by the symmetry of the fibre product. -/
def stageIso : stageDiag' K X₀ f₀ ≅ stageDiag K X₀ f₀ :=
  NatIso.ofComponents (fun L => pullbackSymmetry (toBase k₁ K L) f₀) (fun {L M} g => by
    apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, stageDiag_map_fst, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_fst, stageDiag'_map_snd]
    · erw [Category.assoc, Category.assoc, stageDiag_map_snd, pullbackSymmetry_hom_comp_snd,
        pullbackSymmetry_hom_comp_snd_assoc, stageDiag'_map_fst]; rfl)

attribute [local instance] IsCofiltered.isConnected in
/-- The cone over `stageDiag'` obtained by pulling back along `f₀` the limit cone `Spec K = lim Spec L` and forgetting to `X₀`. -/
def conePB : Cone (stageDiag' K X₀ f₀) :=
  (Over.forget X₀).mapCone ((Over.pullback f₀).mapCone (specOverCone k₁ K))

attribute [local instance] IsCofiltered.isConnected in
/-- `conePB` is a limit cone, since `Over.pullback f₀` and `Over.forget X₀` preserve the cofiltered limit `Spec K = lim Spec L`. -/
def isLimitConePB : IsLimit (conePB K X₀ f₀) :=
  isLimitOfPreserves (Over.forget X₀) (isLimitOfPreserves (Over.pullback f₀)
    (specOverConeIsLimit k₁ K))

theorem conePB_fst (L : (FGIF k₁ K)ᵒᵖ) :
    (conePB K X₀ f₀).π.app L ≫ pullback.fst (toBase k₁ K L) f₀ =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k₁ K))) f₀ ≫
        Spec.map ((fieldCocone k₁ K).ι.app L.unop) :=
  pullback.lift_fst _ _ _

theorem conePB_snd (L : (FGIF k₁ K)ᵒᵖ) :
    (conePB K X₀ f₀).π.app L ≫ pullback.snd (toBase k₁ K L) f₀ =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₁ K))) f₀ :=
  pullback.lift_snd _ _ _

/-- The cone `X₀ ×_{k₁} K ⟶ X₀ ×_{k₁} L`. -/
def stageCone : Cone (stageDiag K X₀ f₀) where
  pt := bc X₀ f₀ K
  π :=
    { app := fun L => bcTower X₀ f₀ L.unop.1 K
      naturality := fun {L M} g => by
        refine (Category.id_comp _).trans ?_
        exact (bcMap_bcTower X₀ f₀ _ _ K (IntermediateField.inclusion (leOfHom g.unop))
          rfl).symm }

/-- `stageCone` is a limit cone: `X₀ ×_{k₁} Spec K` is the limit of the `X₀ ×_{k₁} Spec L` over finitely generated subfields `L ⊆ K`. -/
def stageConeIsLimit : IsLimit (stageCone K X₀ f₀) :=
  IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv (stageIso K X₀ f₀) (conePB K X₀ f₀)).symm
    (isLimitConePB K X₀ f₀))
    (Cone.ext (pullbackSymmetry (Spec.map (CommRingCat.ofHom (algebraMap k₁ K))) f₀) (fun L => by
      apply pullback.hom_ext
      · erw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst]
        erw [conePB_snd]
        exact ((pullbackSymmetry_hom_comp_fst _ _).trans (by simp)).symm.trans (by
          erw [bcTower_fst]; rfl)
      · erw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd]
        erw [conePB_fst, bcTower_snd, pullbackSymmetry_hom_comp_snd_assoc]
        rfl))

theorem fst_isAffineHom {k₃ : Type u} [Field k₃] {i : Algebra k₁ k₃} :
    IsAffineHom (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ k₃)))) := by
  have : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k₁ k₃))) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f₀ _).flip this

theorem fst_quasiCompact {k₃ : Type u} [Field k₃] {i : Algebra k₁ k₃} :
    QuasiCompact (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ k₃)))) := by
  have := fst_isAffineHom (i := i) X₀ f₀
  infer_instance

theorem fst_quasiSeparated {k₃ : Type u} [Field k₃] {i : Algebra k₁ k₃} :
    QuasiSeparated (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ k₃)))) := by
  have := fst_isAffineHom (i := i) X₀ f₀
  infer_instance

theorem stageDiag_map_isAffineHom {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) :
    IsAffineHom ((stageDiag K X₀ f₀).map g) := by
  have h1 : IsAffineHom (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1)))) :=
    fst_isAffineHom X₀ f₀
  have h2 : IsAffineHom (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1)))) :=
    fst_isAffineHom X₀ f₀
  have h3 : IsSeparated (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1)))) := by
    have : IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1))) := inferInstance
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsSeparated)
      (IsPullback.of_hasPullback f₀ _).flip this
  have : IsAffineHom ((stageDiag K X₀ f₀).map g ≫
      pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1)))) := by
    rw [stageDiag_map_fst]
    exact h2
  refine @IsAffineHom.of_comp _ _ _ _ (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ M.unop.1)))) ?_ ?_
  exacts [this, h3]

theorem stageDiag_compactSpace [CompactSpace X₀] (L : (FGIF k₁ K)ᵒᵖ) :
    CompactSpace ((stageDiag K X₀ f₀).obj L) := by
  have : QuasiCompact (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1)))) :=
    fst_quasiCompact X₀ f₀
  change CompactSpace (bc X₀ f₀ L.unop.1)
  exact QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1))))

theorem stageDiag_quasiSeparatedSpace [QuasiSeparatedSpace X₀] (L : (FGIF k₁ K)ᵒᵖ) :
    QuasiSeparatedSpace ((stageDiag K X₀ f₀).obj L) := by
  have : QuasiSeparated (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1)))) :=
    fst_quasiSeparated X₀ f₀
  change QuasiSeparatedSpace (bc X₀ f₀ L.unop.1)
  exact quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ L.unop.1))))

/-- **P1 (sections spread).** -/
theorem exists_stage_section_aux [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    (s : Γ(bc X₀ f₀ K, ⊤)) :
    ∃ (k₂ : IntermediateField k₁ K) (_ : k₂.FG) (s₀ : Γ(bc X₀ f₀ k₂, ⊤)),
      (bcTower X₀ f₀ k₂ K).appTop s₀ = s := by
  haveI := fun {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) => stageDiag_map_isAffineHom K X₀ f₀ g
  haveI := stageDiag_compactSpace K X₀ f₀
  haveI := stageDiag_quasiSeparatedSpace K X₀ f₀
  obtain ⟨L, t, ht⟩ := exists_appTop_π_eq_of_isLimit (stageDiag K X₀ f₀) _
    (stageConeIsLimit K X₀ f₀) s
  exact ⟨L.unop.1, L.unop.2, t, ht.symm⟩

/-- **P1 (uniqueness).** -/
theorem exists_stage_section_eq_aux [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (s₀ s₁ : Γ(bc X₀ f₀ k₂, ⊤))
    (h : (bcTower X₀ f₀ k₂ K).appTop s₀ = (bcTower X₀ f₀ k₂ K).appTop s₁) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG),
      (bcMap X₀ f₀ (IntermediateField.inclusion hk)).appTop s₀ =
        (bcMap X₀ f₀ (IntermediateField.inclusion hk)).appTop s₁ := by
  haveI := fun {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) => stageDiag_map_isAffineHom K X₀ f₀ g
  haveI := stageDiag_compactSpace K X₀ f₀
  haveI := stageDiag_quasiSeparatedSpace K X₀ f₀
  obtain ⟨j, f, hf⟩ := exists_app_map_eq_map_of_isLimit (stageDiag K X₀ f₀) _
    (stageConeIsLimit K X₀ f₀) (i := Opposite.op ⟨k₂, hk₂⟩) isCompact_univ s₀ s₁ h
  exact ⟨j.unop.1, leOfHom f.unop, j.unop.2, hf⟩

end Stage

section Final

variable {k₁ : Type u} [Field k₁]

/-- **P1 (sections spread).**  Same statement as `exists_stage_section` in `GlueB4Line.lean`: for
`X₀` qcqs over `k₁` and `K/k₁`, every global section of `X₀ ×_{k₁} K` is the pullback of a section
over `X₀ ×_{k₁} k₂` for some finitely generated `k₂ ⊆ K`. -/
theorem exists_stage_section_P1 (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (s : Γ(bc X₀ f₀ K, ⊤)) :
    ∃ (k₂ : IntermediateField k₁ K) (_ : k₂.FG) (s₀ : Γ(bc X₀ f₀ k₂, ⊤)),
      (bcTower X₀ f₀ k₂ K).appTop s₀ = s :=
  exists_stage_section_aux K X₀ f₀ s

/-- **P1 (uniqueness).**  As `exists_stage_section_eq` in `GlueB4Line.lean`, but with the
(necessary) extra hypothesis `k₂.FG`: the conclusion produces a finitely generated `k₃ ⊇ k₂`. -/
theorem exists_stage_section_eq_P1 (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (s₀ s₁ : Γ(bc X₀ f₀ k₂, ⊤))
    (h : (bcTower X₀ f₀ k₂ K).appTop s₀ = (bcTower X₀ f₀ k₂ K).appTop s₁) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG),
      (bcMap X₀ f₀ (IntermediateField.inclusion hk)).appTop s₀ =
        (bcMap X₀ f₀ (IntermediateField.inclusion hk)).appTop s₁ :=
  exists_stage_section_eq_aux K X₀ f₀ k₂ hk₂ s₀ s₁ h

end Final

end KLOS.Descent.Glue

end
