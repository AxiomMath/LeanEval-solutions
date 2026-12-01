module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cFam

set_option maxSynthPendingDepth 3

/-!
# Proof of G2.1 (`exists_jacobian_univ`): the Jacobian classifies families of degree-zero bundles

Site-level statements about `Stacks.PicardFunctor.jacobianGrp`, then the scheme-level universal
property.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.R2.G21

section Site

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  (σ : Spec (CommRingCat.of K) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [(picardFunctor B hX hk fb).IsRepresentable]

/-- **Key site-level identity.**  Let `z ∈ Pic(X_T)` have degree zero in the Picard functor,
`χ : T ⟶ J` the classifying morphism, and `g : Spec K ⟶ T` a `K`-point.  Then the point
`g ≫ χ ∈ J(K)` corresponds, under `ptsEquiv`, to the pullback of `z` along `X_K ⟶ X_T`. -/
theorem ptsEquiv_comp_classify (T : BigFppfOver B (Spec (CommRingCat.of K)) hk)
    (z : picardAt B hX hk fb T)
    (hz : toPicardFunctorHom B hX hk fb T z ∈ degreeZeroAddSubgroup B hX hk fb σ hσ T)
    (g : fieldObj B hk K hk ⟶ T) :
    (Pointed.ptsEquiv B hX hk fb σ hσ K hk
      (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map g ≫
        (Additive.toMul ((jacobianHomAddEquiv B hX hk fb σ hσ T).symm
          ⟨toPicardFunctorHom B hX hk fb T z, hz⟩))))).1 =
    schemePicardPullbackHom (baseChangeMap B hX hk fb g)
      (Stacks.GluePicard.picardModelAddEquiv (baseChange B hX hk fb T).toRingedSpace z) := by
  have key : ∀ (q : Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K))) :
      Over (Spec (CommRingCat.of K))) ⟶ (jacobianGrp B hX hk fb σ hσ).X)),
      Pointed.ptsEquiv B hX hk fb σ hσ K hk q = degreeZeroFieldAddEquiv B hX hk fb σ hσ K hk
        (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk K hk) q) := by
    intro q
    simp only [Pointed.ptsEquiv, jacobianFieldPointsAddEquiv, AddEquiv.trans_apply]
    exact congrArg (fun z => degreeZeroFieldAddEquiv B hX hk fb σ hσ K hk
      (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk K hk) z))
      (Additive.toMul.injective
        ((Stacks.Groupoids.fieldPointsMulEquiv K (jacobianGrp B hX hk fb σ hσ).X).symm_apply_apply
          q.toMul))
  rw [key]
  have hc := jacobianHomAddEquiv_comp B hX hk fb σ hσ g
    (Additive.toMul ((jacobianHomAddEquiv B hX hk fb σ hσ T).symm
      ⟨toPicardFunctorHom B hX hk fb T z, hz⟩))
  erw [hc]
  erw [AddEquiv.apply_symm_apply]
  change picardFieldAddEquiv B hX hk fb σ hσ K hk
    ((picardFunctor B hX hk fb).map g.op (toPicardFunctorHom B hX hk fb T z)) = _
  rw [picardFunctor_map_toPicardFunctorHom, picardFieldAddEquiv_toPicardFunctorHom,
    schemePicardPullbackHom_picardModelAddEquiv]

/-- **Degree zero can be tested on field points of the test scheme.** -/
theorem mem_degreeZero_of_fieldPoints (T : BigFppfOver B (Spec (CommRingCat.of K)) hk)
    (z : picardAt B hX hk fb T)
    (hpts : ∀ t : (BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hk).obj T,
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (hL : B.Contains (Spec (CommRingCat.of L)))
        (g : fieldObj B hk L hL ⟶ T)
        (t' : (BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hk).obj (fieldObj B hk L hL)),
        B.inclusion.map g.left t' = t)
    (hz : ∀ (L : Type u) [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))
        (g : fieldObj B hk L hL ⟶ T),
      picardDegree L (fieldCurve B hX hk fb L hL) (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)
        (Stacks.GluePicard.picardModelAddEquiv
          (baseChange B hX hk fb (fieldObj B hk L hL)).toRingedSpace
          (picardMap B hX hk fb g z)) = 0) :
    toPicardFunctorHom B hX hk fb T z ∈ degreeZeroAddSubgroup B hX hk fb σ hσ T := by
  intro t
  obtain ⟨L, _, _, hL, g, t', rfl⟩ := hpts t
  change curveFibreDegree B hX hk fb σ hσ T (toPicardFunctorHom B hX hk fb T z) _ = 0
  rw [curveFibreDegree, ← fibreDegree_map, picardFunctor_map_toPicardFunctorHom,
    fibreDegree_fieldObj]
  exact hz L hL g

end Site

theorem exists_specHom_field {M L : Type u} [Field M] [Field L]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of M)) :
    ∃ φ : M →+* L, Spec.map (CommRingCat.ofHom φ) = f := by
  obtain ⟨g, hg⟩ := Scheme.Spec.map_surjective f
  exact ⟨g.unop.hom, by simpa using hg⟩

/-- Transport of the degree-zero hypothesis along an equality of structure morphisms. -/
theorem famPull_mem_congr {M : Type u} [Field M] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of M))
    (S : Over (Spec (CommRingCat.of M))) {L : Type u} [Field L]
    (x : Spec (CommRingCat.of L) ⟶ S.left) (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of M)) (hxa : x ≫ S.hom = a) (N : (famScheme s S).picardGroup)
    (h : pullbackPicardHom (famPull s S x) N ∈ picDegZero (pullback.snd s (x ≫ S.hom))) :
    pullbackPicardHom (pullback.map s a s S.hom (𝟙 X) x (𝟙 _) (by simp) (by simp [hxa])) N ∈
      picDegZero (pullback.snd s a) := by
  subst hxa; exact h

/-! ### The scheme-level universal property -/

theorem exists_jacobian_univ_proof {M : Type u} [Field M] [IsAlgClosed M] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of M)) (h1 : SmoothOfRelativeDimension 1 s)
    (h2 : IsProjectiveMorphism s) (h3 : KLOS.Neron.GeomConnectedFibres s)
    (σ : Spec (CommRingCat.of M) ⟶ X) (hσ : σ ≫ s = 𝟙 _) :
    ∃ (J : Over (Spec (CommRingCat.of M))) (_ : GrpObj J) (_ : IsCommMonObj J)
      (_ : IsAbelianVariety M J)
      (aj : Multiplicative (picDegZero s) →* PtsAt J (RingHom.id M)), Function.Bijective aj ∧
      ∀ (S : Over (Spec (CommRingCat.of M))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
        (N : (famScheme s S).picardGroup),
        (∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ S.left),
          pullbackPicardHom (famPull s S x) N ∈ picDegZero (pullback.snd s (x ≫ S.hom))) →
        ∃ χ : S ⟶ J, ∀ (b : (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
              Over (Spec (CommRingCat.of M))) ⟶ S)
            (hb : pullbackPicardHom (ptPull s S b) N ∈ picDegZero s),
          b ≫ χ = aj (Multiplicative.ofAdd ⟨pullbackPicardHom (ptPull s S b) N, hb⟩) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances M X s h1 h2 h3
  obtain ⟨B, hX, hk, fb, rfl⟩ := KLOS.MordellWeil.Jacobian.exists_bigFppfSite_data s
  haveI := KLOS.MordellWeil.Jacobian.isRepresentable_picardFunctor B hX hk fb
  obtain ⟨p1, p2, p3⟩ := KLOS.MordellWeil.Jacobian.picardDegreeZero_proper_smooth_integral
    B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ p1 p2 p3
  have hJ : IsAbelianVariety M (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety M
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  haveI : IsIso (pullback.fst (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (RingHom.id M)))) := by
    rw [spec_id_eq']; infer_instance
  let eIso : extCurve (B.inclusion.map fb) (RingHom.id M) ≅ B.inclusion.obj (B.obj hX) :=
    asIso (pullback.fst _ _)
  have hcomp : eIso.hom ≫ B.inclusion.map fb = extCurveπ (B.inclusion.map fb) (RingHom.id M) := by
    show pullback.fst _ _ ≫ B.inclusion.map fb = pullback.snd _ _
    exact (pullback.condition (f := B.inclusion.map fb)
      (g := Spec.map (CommRingCat.ofHom (RingHom.id M)))).trans (by simp)
  let tr := KLOS.Neron.Spec.picDegZeroEquiv eIso (B.inclusion.map fb)
    (extCurveπ (B.inclusion.map fb) (RingHom.id M)) hcomp
  let aj : Multiplicative (picDegZero (B.inclusion.map fb)) →* PtsAt (jacobianGrp B hX hk fb σ hσ).X (RingHom.id M) :=
    (Pointed.ajHom B hX hk fb σ hσ (RingHom.id M) hk).comp tr.toMonoidHom
  have hbij : Function.Bijective aj := by
    have hA : Function.Bijective (Pointed.ajHom B hX hk fb σ hσ (RingHom.id M) hk) := by
      constructor
      · intro x y h
        exact Multiplicative.toAdd.injective
          ((Pointed.ajEquiv B hX hk fb σ hσ (RingHom.id M) hk).injective (Additive.toMul.injective h))
      · intro y
        exact ⟨Multiplicative.ofAdd ((Pointed.ajEquiv B hX hk fb σ hσ (RingHom.id M) hk).symm
          (Additive.ofMul y)), by
          change Additive.toMul (Pointed.ajEquiv B hX hk fb σ hσ (RingHom.id M) hk
            ((Pointed.ajEquiv B hX hk fb σ hσ (RingHom.id M) hk).symm (Additive.ofMul y))) = y
          rw [AddEquiv.apply_symm_apply]; rfl⟩
    exact hA.comp tr.bijective
  refine ⟨(jacobianGrp B hX hk fb σ hσ).X, inferInstance,
    isCommMonObj_of_isProper_of_geometricallyIntegral _, hJ, aj, hbij, ?_⟩
  intro S _ _ N hdeg
  have hS : B.Contains S.left :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact S.hom) hk
  let T : BigFppfOver B (Spec (CommRingCat.of M)) hk :=
    Over.mk (ObjectProperty.homMk (X := B.obj hS) (Y := B.obj hk) S.hom)
  let z : picardAt B hX hk fb T := N
  have hzL : ∀ (L : Type u) [Field L] [Algebra M L] (hL : B.Contains (Spec (CommRingCat.of L)))
      (g : fieldObj B hk L hL ⟶ T),
      picardDegree L (fieldCurve B hX hk fb L hL)
        (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)
        (Stacks.GluePicard.picardModelAddEquiv
          (baseChange B hX hk fb (fieldObj B hk L hL)).toRingedSpace
          (picardMap B hX hk fb g z)) = 0 := by
    intro L _ _ hL g
    have hxa : B.inclusion.map g.left ≫ S.hom = Spec.map (CommRingCat.ofHom (algebraMap M L)) := by
      have h := congrArg B.inclusion.map (Over.w g)
      rw [Functor.map_comp] at h
      exact h
    have hm := famPull_mem_congr (B.inclusion.map fb) S (B.inclusion.map g.left) _ hxa N
      (hdeg L (B.inclusion.map g.left))
    rw [Pointed.mem_picDegZero_iff _ (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)] at hm
    rw [Stacks.Picard.picardDegree_picardModelAddEquiv]
    rw [KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass] at hm
    exact hm
  have hpts : ∀ t : (BigFppfOver.toScheme B (Spec (CommRingCat.of M)) hk).obj T,
      ∃ (L : Type u) (_ : Field L) (_ : Algebra M L) (hL : B.Contains (Spec (CommRingCat.of L)))
        (g : fieldObj B hk L hL ⟶ T)
        (t' : (BigFppfOver.toScheme B (Spec (CommRingCat.of M)) hk).obj (fieldObj B hk L hL)),
        B.inclusion.map g.left t' = t := by
    intro t
    obtain ⟨φ, hφ⟩ := exists_specHom_field (S.left.fromSpecResidueField t ≫ S.hom)
    letI : Algebra M (S.left.residueField t) := φ.toAlgebra
    have hL : B.Contains (Spec (CommRingCat.of (S.left.residueField t))) :=
      (Scheme.size_le_of_mono_quasiCompact (S.left.fromSpecResidueField t)).trans_lt hS
    refine ⟨S.left.residueField t, inferInstance, inferInstance, hL,
      Over.homMk (ObjectProperty.homMk (S.left.fromSpecResidueField t)) ?_,
      IsLocalRing.closedPoint _, ?_⟩
    · apply ObjectProperty.hom_ext
      exact hφ.symm
    · exact Scheme.fromSpecResidueField_apply _ _
  have hz := mem_degreeZero_of_fieldPoints B hX hk fb σ hσ T z hpts hzL
  let χ : S ⟶ (jacobianGrp B hX hk fb σ hσ).X :=
    Additive.toMul ((jacobianHomAddEquiv B hX hk fb σ hσ T).symm
      ⟨toPicardFunctorHom B hX hk fb T z, hz⟩)
  refine ⟨χ, fun b hb => ?_⟩
  let gb : fieldObj B hk M hk ⟶ T :=
    Over.homMk (ObjectProperty.homMk b.left) (by
      apply ObjectProperty.hom_ext
      have := Over.w b
      exact this)
  have key := ptsEquiv_comp_classify B hX hk fb σ hσ T z hz gb
  apply Additive.ofMul.injective
  change Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map gb ≫ χ) =
    Pointed.ajEquiv B hX hk fb σ hσ (RingHom.id M) hk
      (Multiplicative.toAdd (tr (Multiplicative.ofAdd ⟨pullbackPicardHom (ptPull (B.inclusion.map fb) S b) N, hb⟩)))
  unfold Pointed.ajEquiv
  rw [AddEquiv.trans_apply]
  refine (AddEquiv.eq_symm_apply _).mpr (Subtype.ext ?_)
  erw [key]
  have hc : eIso.hom ≫ ptPull (B.inclusion.map fb) S b = Stacks.PicardFunctor.baseChangeMap B hX hk fb gb := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      erw [pullback.lift_fst]
      erw [pullback.lift_fst]
      simp only [Category.comp_id]
      rfl
    · rw [Category.assoc]
      erw [pullback.lift_snd]
      erw [pullback.lift_snd]
      rw [← Category.assoc, hcomp]
      rfl
  change _ = Stacks.GluePicard.picardModelAddEquiv _
    (pullbackPicardHom eIso.hom (pullbackPicardHom (ptPull (B.inclusion.map fb) S b) N))
  rw [← pullbackPicardHom_comp_apply, hc, KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass,
    ← schemePicardPullbackHom_picardModelAddEquiv]
  rfl

end KLOS.Neron.Spec.R2.G21

end
