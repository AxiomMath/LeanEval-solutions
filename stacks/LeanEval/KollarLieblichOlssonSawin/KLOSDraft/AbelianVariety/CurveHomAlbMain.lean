module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomAlbExists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomAlbAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Albanese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories

set_option maxSynthPendingDepth 3

/-!
# `albanese_generic` (node C2a): the Albanese property of `Jac(C)` over an extension field

`Alb = Jac(C)` over the algebraically closed field `k` (for the base point `c`), its base change
`Jac(C)_F` represents `Pic⁰_{C_F/F,c_F}` (`CurveHomAlbBC`), the Abel–Jacobi morphism commutes with
base change (`CurveHomAlbAJ`), and `jacobian_albanese` over `F` gives the factorisation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.AV KLOS.Descent Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

theorem specMap_algebraMap_self (F : Type u) [Field F] :
    Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 (Spec (CommRingCat.of F)) := by
  exact Spec.map_id (CommRingCat.of F)

end KLOS.AV

namespace KLOS.Descent

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

theorem albanese_generic_aux (F : Type u) [Field F] [Algebra k F]
    (C : Over (Spec (CommRingCat.of k))) (hC1 : IsCurve k C.hom) (hC2 : IsProper C.hom)
    (hC3 : Smooth C.hom) (hC4 : GeometricallyIrreducible C.hom) (hC5 : IsProjectiveVariety k C.hom)
    (c : constPts C k)
    (B : Over (Spec (CommRingCat.of F))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F B]
    (Ψ : (baseChangeFun k F).obj C ⟶ B)
    (h0 : evalAt (A := F) (A' := F) Ψ (constPtsMap (Algebra.ofId k F) c) = 1) :
    ∃ (Alb : Over (Spec (CommRingCat.of k))) (_ : GrpObj Alb) (_ : IsCommMonObj Alb)
      (_ : IsAbelianVariety k Alb) (α : C ⟶ Alb)
      (lam : (baseChangeFun k F).obj Alb ⟶ B) (_ : IsMonHom lam),
      ∀ c'' : constPts C k, evalAt (A := F) (A' := F) Ψ (constPtsMap (Algebra.ofId k F) c'') =
        evalAt (A := F) (A' := F) lam (constPtsMap (Algebra.ofId k F) (c'' ≫ α)) := by
  classical
  set g : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of k) := specStruct k F with hg
  set f := C.hom with hf
  haveI := hC1
  haveI := hC2
  haveI := hC3
  haveI := hC4
  haveI : SmoothOfRelativeDimension 1 f := Stacks.RigidifiedPicard.smoothOfRelativeDimension_one_of_isCurve k f
  have hσ : c.left ≫ f = 𝟙 _ := by
    have h := Over.w c
    rw [h]
    exact KLOS.AV.specMap_algebraMap_self k
  have hproj : IsProjectiveMorphism f := isProjectiveMorphism_of_isProper_of_isCurve k f
  obtain ⟨J, ⟨e⟩, hJsm⟩ :=
    KLOS.AV.exists_smooth_grp_iso_functorZero_of_isAlgClosed f hproj c.left hσ
  have hdim := topologicalKrullDim_fiber_le_one_of_isCurve k f
  have hdimX : topologicalKrullDim C.left ≤ 1 :=
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  haveI : IsAbelianVariety k J.X :=
    isAbelianVariety_of_iso_functorZero_field f hdim c.left hσ e hdimX
  haveI : IsCommMonObj J.X := isCommMonObj_of_isProper_of_geometricallyIntegral J.X
  -- the base change
  have hpb : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
  haveI : IsCurve F (pullback.snd f g) := isCurve_pullback_snd_of_smooth k F f
  haveI : GeometricallyIrreducible (pullback.snd f g) := MorphismProperty.of_isPullback hpb ‹_›
  haveI : SmoothOfRelativeDimension 1 (pullback.snd f g) :=
    Stacks.RigidifiedPicard.smoothOfRelativeDimension_one_of_isCurve F _
  have hdim' := topologicalKrullDim_fiber_le_one_of_isCurve F (pullback.snd f g)
  have hdimX' : topologicalKrullDim (pullback f g : Scheme.{u}) ≤ 1 :=
    (IsCurve.topologicalKrullDim_eq_one (k := F) (f := pullback.snd f g)).le
  set σ' := baseSection f c.left hσ g with hσ'
  have hσ'' := baseSection_snd f c.left hσ g
  set e' := jacobianBaseChange f hdim c.left hσ e g hdim' with he'
  haveI : Smooth (pullbackGrp g J).X.hom :=
    inferInstanceAs (Smooth (pullback.snd J.X.hom g))
  haveI : IsAbelianVariety F (pullbackGrp g J).X :=
    isAbelianVariety_of_iso_functorZero_field (pullback.snd f g) hdim' σ' hσ'' e' hdimX'
  haveI : IsCommMonObj (pullbackGrp g J).X :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (pullbackGrp g J).X
  obtain ⟨-, -, huniv⟩ := jacobian_albanese (pullback.snd f g) hdim' σ' hσ'' e' hdimX'
  have hΨ : sectionPoint (pullback.snd f g) σ' hσ'' (𝟙_ (Over (Spec (CommRingCat.of F)))) ≫ Ψ =
      η[B] := by
    let τ : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F F))) :=
      Over.homMk (𝟙 _) (by simp [KLOS.AV.specMap_algebraMap_self])
    have h1 : τ ≫ liftPt (A := F) (A' := F) (constPtsMap (Algebra.ofId k F) c) =
        sectionPoint (pullback.snd f g) σ' hσ'' (𝟙_ (Over (Spec (CommRingCat.of F)))) := by
      ext1
      apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc, liftPt_left_fst]
        simp [τ, constPtsMap, σ', hg, specStruct]
        exact (baseSection_fst f (Over.Hom.left c) hσ g).symm
      · rw [Over.comp_left, Category.assoc, liftPt_left_snd]
        simp [τ, σ', specMap_algebraMap_self]
        exact (baseSection_snd f (Over.Hom.left c) hσ g).symm
    have h2 : τ ≫ (1 : PtsAt B (algebraMap F F)) = η[B] := by
      rw [Hom.one_def, ← Category.assoc]
      have : τ ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
      rw [this, Category.id_comp]
    calc _ = τ ≫ liftPt (A := F) (A' := F) (constPtsMap (Algebra.ofId k F) c) ≫ Ψ := by
          rw [← Category.assoc, h1]
      _ = τ ≫ (1 : PtsAt B (algebraMap F F)) := by rw [← h0]; rfl
      _ = η[B] := h2
  obtain ⟨lam, ⟨hlam, hlamα⟩, -⟩ := huniv B Ψ hΨ
  refine ⟨J.X, inferInstance, inferInstance, inferInstance,
    abelJacobi f hdim c.left hσ e, lam, hlam, ?_⟩
  intro c''
  have hAJ := abelJacobi_baseChange f hdim c.left hσ e g hdim'
  rw [← hlamα, hAJ]
  exact (evalAt_map (A := F) (A' := F) (abelJacobi f hdim c.left hσ e) lam _).trans rfl

end KLOS.Descent

end
