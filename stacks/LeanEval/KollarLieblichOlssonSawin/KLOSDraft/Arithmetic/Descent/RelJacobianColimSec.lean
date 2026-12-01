module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadColim
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

set_option maxSynthPendingDepth 3

/-!
# `K ⊗ A` as a limit of the `L ⊗ A`, `L ⊆ K` finitely generated subfields
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct KLOS.Descent.Glue

universe u

namespace KLOS.Descent.ColimSec

variable (k A K : Type u) [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]

/-- `L ↦ L ⊗_k A` for `L` finitely generated subfields of `K`. -/
def ftFun : FGIF k K ⥤ CommRingCat.{u} where
  obj L := CommRingCat.of (L.1 ⊗[k] A)
  map {L M} h := CommRingCat.ofHom
    (Algebra.TensorProduct.map (IntermediateField.inclusion (leOfHom h)) (AlgHom.id k A)).toRingHom
  map_id L := by
    apply CommRingCat.hom_ext
    have : IntermediateField.inclusion (le_refl L.1) = AlgHom.id k L.1 := by ext; rfl
    simp [this, Algebra.TensorProduct.map_id]
  map_comp {L M N} f g := by
    apply CommRingCat.hom_ext
    have : IntermediateField.inclusion (leOfHom (f ≫ g)) =
        (IntermediateField.inclusion (leOfHom g)).comp (IntermediateField.inclusion (leOfHom f)) := by
      ext; rfl
    simp only [this, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    have h2 := Algebra.TensorProduct.map_comp (IntermediateField.inclusion (leOfHom g))
      (IntermediateField.inclusion (leOfHom f)) (AlgHom.id k A) (AlgHom.id k A)
    rw [AlgHom.comp_id] at h2
    rw [h2]
    rfl

/-- the cocone `L ⊗ A → K ⊗ A`. -/
def ftCocone : Cocone (ftFun k A K) where
  pt := CommRingCat.of (K ⊗[k] A)
  ι :=
  { app := fun L => CommRingCat.ofHom
      (Algebra.TensorProduct.map L.1.val (AlgHom.id k A)).toRingHom
    naturality := fun {L M} h => by
      apply CommRingCat.hom_ext
      have h2 := Algebra.TensorProduct.map_comp M.1.val (IntermediateField.inclusion (leOfHom h))
        (AlgHom.id k A) (AlgHom.id k A)
      rw [AlgHom.comp_id] at h2
      have : M.1.val.comp (IntermediateField.inclusion (leOfHom h)) = L.1.val := by ext; rfl
      rw [this] at h2
      simp only [ftFun, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact (congrArg AlgHom.toRingHom h2).symm }

theorem ftCocone_injective (L : FGIF k K) : Function.Injective ((ftCocone k A K).ι.app L) := by
  intro x y hxy
  have hxy' : Algebra.TensorProduct.map L.1.val (AlgHom.id k A) x =
      Algebra.TensorProduct.map L.1.val (AlgHom.id k A) y := hxy
  have hinj : Function.Injective (LinearMap.rTensor A L.1.val.toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  exact hinj hxy'

theorem ftCocone_map_apply {L M : FGIF k K} (h : L ≤ M) (y : L.1 ⊗[k] A) :
    (ftCocone k A K).ι.app M ((ftFun k A K).map (homOfLE h) y) = (ftCocone k A K).ι.app L y := by
  have := (ftCocone k A K).w (homOfLE h)
  exact congrArg (fun φ => φ y) (congrArg (fun φ => (CommRingCat.Hom.hom φ)) this)

theorem ftCocone_surj (x : K ⊗[k] A) :
    ∃ (L : FGIF k K) (y : L.1 ⊗[k] A), (ftCocone k A K).ι.app L y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⟨⊥, IntermediateField.fg_bot⟩, 0, map_zero _⟩
  | tmul w a =>
    refine ⟨⟨IntermediateField.adjoin k {w}, ⟨{w}, by simp⟩⟩,
      ⟨w, IntermediateField.mem_adjoin_simple_self k w⟩ ⊗ₜ a, ?_⟩
    rfl
  | add x y hx hy =>
    obtain ⟨S, u, hu⟩ := hx
    obtain ⟨T, v, hv⟩ := hy
    let U : FGIF k K := ⟨S.1 ⊔ T.1, IntermediateField.fg_sup S.2 T.2⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, (ftFun k A K).map (homOfLE hSU) u + (ftFun k A K).map (homOfLE hTU) v, ?_⟩
    rw [map_add, ftCocone_map_apply, ftCocone_map_apply, hu, hv]
    rfl

/-- The cocone of `L ↦ L ⊗[k] A` over finitely generated intermediate fields `L` of `K / k` is a colimit cocone in `CommRingCat`, with vertex `K ⊗[k] A`. -/
noncomputable def ftCoconeIsColimit : IsColimit (ftCocone k A K) := by
  haveI : PreservesColimitsOfShape (FGIF k K) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FGIF k K) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨S, y, hy⟩ := ftCocone_surj k A K x
    exact ⟨S, y, hy.symm⟩
  · intro S T x y hxy
    let U : FGIF k K := ⟨S.1 ⊔ T.1, IntermediateField.fg_sup S.2 T.2⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, homOfLE hSU, homOfLE hTU, ftCocone_injective k A K U ?_⟩
    exact (ftCocone_map_apply k A K hSU x).trans (hxy.trans (ftCocone_map_apply k A K hTU y).symm)

section Scheme

open KLOS.Neron.Spec

/-- `L ↦ Spec (L ⊗ A)`. -/
def ftSpec : (FGIF k K)ᵒᵖ ⥤ Scheme.{u} := (ftFun k A K).op ⋙ Scheme.Spec

/-- The image under `Spec` of the opposite of `ftCocone`: a cone over `ftSpec` with vertex `Spec (K ⊗[k] A)`. -/
def ftSpecCone : Cone (ftSpec k A K) := Scheme.Spec.mapCone (ftCocone k A K).op

/-- `ftSpecCone` is a limit cone, since `Spec` sends the colimit `ftCocone` to a limit. -/
def ftSpecIsLimit : IsLimit (ftSpecCone k A K) :=
  isLimitOfPreserves Scheme.Spec (ftCoconeIsColimit k A K).op

/-- `A → L ⊗ A`. -/
def ftBaseHom (L : FGIF k K) : CommRingCat.of A ⟶ (ftFun k A K).obj L :=
  CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] L.1 ⊗[k] A).toRingHom

/-- The morphism of diagrams `Spec (L ⊗ A) ⟶ Spec A` induced by `A → L ⊗ A`, i.e. `ftSpec` over the constant diagram `Spec A`. -/
def ftToBase : ftSpec k A K ⟶ (Functor.const (FGIF k K)ᵒᵖ).obj (Spec (CommRingCat.of A)) where
  app L := Spec.map (ftBaseHom k A K L.unop)
  naturality {L M} f := by
    show Spec.map ((ftFun k A K).map f.unop) ≫ Spec.map (ftBaseHom k A K M.unop) =
      Spec.map (ftBaseHom k A K L.unop) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1

instance (L M : (FGIF k K)ᵒᵖ) (f : L ⟶ M) : IsAffineHom ((ftSpec k A K).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map ((ftFun k A K).map f.unop)))

instance (L : (FGIF k K)ᵒᵖ) : CompactSpace ((ftSpec k A K).obj L) :=
  inferInstanceAs (CompactSpace (Spec ((ftFun k A K).obj L.unop)))

/-- `L ⊗ A → L' ⊗ A` induced by `ι : L → L'`. -/
def mapHom {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    L ⊗[k] A →ₐ[k] L' ⊗[k] A :=
  Algebra.TensorProduct.map ι (AlgHom.id k A)

theorem mapHom_comp_incl {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') :
    (mapHom k A ι).toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom =
      (Algebra.TensorProduct.includeRight : A →ₐ[k] L' ⊗[k] A).toRingHom := by
  ext x
  simp [mapHom]

/-- **Uniqueness of spreading**: two `J`-points over `L ⊗ A` which agree over `K ⊗ A` agree over
`M ⊗ A` for a larger finitely generated subfield `M`. -/
theorem exists_stage_pts_eq (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    [LocallyOfFiniteType J.hom] (L : FGIF k K)
    (s t : PtsAt J (Algebra.TensorProduct.includeRight : A →ₐ[k] L.1 ⊗[k] A).toRingHom)
    (h : PtsAt.map J (mapHom k A L.1.val).toRingHom (mapHom_comp_incl k A _) s =
      PtsAt.map J (mapHom k A L.1.val).toRingHom (mapHom_comp_incl k A _) t) :
    ∃ (M : FGIF k K) (hLM : L ≤ M),
      PtsAt.map J (mapHom k A (IntermediateField.inclusion hLM)).toRingHom
        (mapHom_comp_incl k A _) s =
      PtsAt.map J (mapHom k A (IntermediateField.inclusion hLM)).toRingHom
        (mapHom_comp_incl k A _) t := by
  have ha : (ftToBase k A K).app (Opposite.op L) = s.left ≫ J.hom := by
    exact (Over.w s).symm
  have hb : (ftToBase k A K).app (Opposite.op L) = t.left ≫ J.hom := by
    exact (Over.w t).symm
  have hab : (ftSpecCone k A K).π.app (Opposite.op L) ≫ s.left =
      (ftSpecCone k A K).π.app (Opposite.op L) ≫ t.left := by
    exact congrArg (fun m => m.left) h
  obtain ⟨M, hLM, heq⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType (ftSpec k A K)
    (ftToBase k A K) J.hom (ftSpecCone k A K) (ftSpecIsLimit k A K) s.left t.left ha hb hab
  refine ⟨M.unop, leOfHom hLM.unop, ?_⟩
  apply Over.OverMorphism.ext
  exact heq

end Scheme

end KLOS.Descent.ColimSec
end
