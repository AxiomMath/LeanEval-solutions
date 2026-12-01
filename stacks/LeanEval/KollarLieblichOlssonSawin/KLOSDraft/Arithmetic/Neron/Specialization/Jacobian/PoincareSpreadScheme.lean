module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PoincareSpreadRing
public import StacksFrontier.AlgebraicGeometry.Limits.FibreProductLimit
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional

set_option maxSynthPendingDepth 3

/-!
# `X_S = lim_{s ∈ S} X_s` as a limit of schemes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2.PS

variable {B : Type u} [CommRing B] (S : Submonoid B) (BS : Type u) [CommRing BS] [Algebra B BS]
  [IsLocalization S BS]

/-- The diagram of affine schemes `s ↦ Spec B[1/s]`. -/
def specDiagram : (Idx S)ᵒᵖ ⥤ Scheme.{u} := (ringDiagram S).op ⋙ Scheme.Spec

/-- The cone with vertex `Spec S⁻¹B`. -/
def specCone : Cone (specDiagram S) := Scheme.Spec.mapCone (cocone (S := S) BS).op

def isLimitSpecCone : IsLimit (specCone S BS) :=
  isLimitOfPreserves Scheme.Spec (isColimitCocone (S := S) BS).op

variable {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of B))

instance : IsCofiltered (Idx S)ᵒᵖ := inferInstance
instance : IsConnected (Idx S)ᵒᵖ := IsCofiltered.isConnected _

/-- `Spec B[1/s] → Spec B`. -/
def βnat : specDiagram S ⟶ (Functor.const (Idx S)ᵒᵖ).obj (Spec (CommRingCat.of B)) where
  app i := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away i.unop.1)))
  naturality {i j} f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    refine Eq.trans ?_ (Category.comp_id _).symm
    show Spec.map (CommRingCat.ofHom (tr ((Idx.le_def S).1 f.unop.le))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away j.unop.1))) =
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away i.unop.1)))
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact RingHom.congr_fun (tr_comp ((Idx.le_def S).1 f.unop.le)) x

/-- `q` as a natural transformation of constant diagrams. -/
def αnat : (Functor.const (Idx S)ᵒᵖ).obj X ⟶ (Functor.const (Idx S)ᵒᵖ).obj (Spec (CommRingCat.of B)) :=
  (Functor.const (Idx S)ᵒᵖ).map q

/-- The diagram `s ↦ X ×_B Spec B[1/s]`. -/
@[implicit_reducible]
def stageDiagram : (Idx S)ᵒᵖ ⥤ Scheme.{u} :=
  FibreProductLimit.diagram (αnat S q) (βnat S)

def stageCone : Cone (stageDiagram S q) :=
  FibreProductLimit.cone (αnat S q) (βnat S) (cA := constCone (Idx S)ᵒᵖ X)
    (cB := specCone S BS) (cC := constCone (Idx S)ᵒᵖ (Spec (CommRingCat.of B))) q
    (Spec.map (CommRingCat.ofHom (algebraMap B BS))) (fun i => by simp [αnat] <;> rfl)
    (fun i => by
      show Spec.map (CommRingCat.ofHom (toBS BS i.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away i.unop.1))) =
          Spec.map (CommRingCat.ofHom (algebraMap B BS)) ≫ 𝟙 _
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      exact RingHom.congr_fun (toBS_comp BS i.unop) x)

def isLimitStageCone : IsLimit (stageCone S BS q) :=
  FibreProductLimit.isLimit (αnat S q) (βnat S) _ _ _ _ (isLimitConstCone _ X) (isLimitSpecCone S BS)
    (isLimitConstCone _ _)

theorem affineHom_fst {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsAffineHom g] :
    IsAffineHom (pullback.fst f g) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback f g).flip ‹_›

section Inst

variable [QuasiCompact q] [QuasiSeparated q]

instance stage_compact (i : (Idx S)ᵒᵖ) : CompactSpace ((stageDiagram S q).obj i) := by
  show CompactSpace (pullback q (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away i.unop.1)))) : Scheme.{u})
  have h : QuasiCompact (pullback.snd q (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away i.unop.1))))) := inferInstance
  have := (quasiCompact_iff_forall_isAffineOpen.1 h) ⊤ (isAffineOpen_top _)
  exact ⟨by simpa using this⟩

instance stage_qs (i : (Idx S)ᵒᵖ) : QuasiSeparatedSpace ((stageDiagram S q).obj i) := by
  show QuasiSeparatedSpace (pullback q (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away i.unop.1)))) : Scheme.{u})
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd q (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away i.unop.1)))))

/-- The projection `X ×_B Spec B[1/s] → X`. -/
@[implicit_reducible]
def stageFst (i : (Idx S)ᵒᵖ) : (stageDiagram S q).obj i ⟶ X :=
  pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away i.unop.1))))

theorem stage_map_fst {i j : (Idx S)ᵒᵖ} (e : i ⟶ j) :
    (stageDiagram S q).map e ≫ stageFst S q j = stageFst S q i :=
  FibreProductLimit.diagram_map_fst (αnat S q) (βnat S) e

instance stage_fst_sep (i : (Idx S)ᵒᵖ) : IsSeparated (stageFst S q i) :=
  inferInstanceAs (IsSeparated (pullback.fst q (Spec.map (CommRingCat.ofHom
    (algebraMap B (Localization.Away i.unop.1))))))

instance stage_fst_affine (i : (Idx S)ᵒᵖ) : IsAffineHom (stageFst S q i) :=
  affineHom_fst _ _

instance stage_affineHom {i j : (Idx S)ᵒᵖ} (e : i ⟶ j) : IsAffineHom ((stageDiagram S q).map e) := by
  have h1 : IsAffineHom ((stageDiagram S q).map e ≫ stageFst S q j) := by
    rw [stage_map_fst]; infer_instance
  exact IsAffineHom.of_comp _ (stageFst S q j)

end Inst

end KLOS.Neron.Spec.R2.PS

end
