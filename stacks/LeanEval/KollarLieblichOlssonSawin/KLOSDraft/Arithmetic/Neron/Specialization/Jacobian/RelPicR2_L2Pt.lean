module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Statements

set_option maxSynthPendingDepth 3

/-!
# The pointed Jacobian carries a universal line bundle

For a pointed curve `C/K` and its Jacobian `J` (`CurveAJPointed`), every `K`-morphism `mu : S → J`
from a scheme `S` of the site corresponds to a degree-zero point of the Picard functor, which lifts
(`surjective_toPicardFunctorHom`, the curve being pointed over the base `Spec K`) to a line bundle
`N` on `C ×_K S` whose restriction to every field point has class `mu(x)` under the Abel–Jacobi map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Pointed

section Qx

variable {K : Type u} [Field K] {C S : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of K))
  (s : S ⟶ Spec (CommRingCat.of K)) {L : Type u} [Field L] (φ : K →+* L)

/-- `C_L ⟶ C ×_K S` attached to a point `x : Spec L → S` over `φ`. -/
def qxP (x : Spec (CommRingCat.of L) ⟶ S) (hx : x ≫ s = Spec.map (CommRingCat.ofHom φ)) :
    extCurve f φ ⟶ pullback f s :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ x) (by
    rw [Category.assoc, hx]; exact pullback.condition)

end Qx


section Univ

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  (σ : Spec (CommRingCat.of K) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [(picardFunctor B hX hk fb).IsRepresentable]


theorem ptsEquiv_eq (L : Type u) [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))
    (q : Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) :
        Over (Spec (CommRingCat.of K))) ⟶ (jacobianGrp B hX hk fb σ hσ).X)) :
    ptsEquiv B hX hk fb σ hσ L hL q = degreeZeroFieldAddEquiv B hX hk fb σ hσ L hL
      (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk L hL) q) := by
  simp only [ptsEquiv, jacobianFieldPointsAddEquiv, AddEquiv.trans_apply]
  exact congrArg (fun z => degreeZeroFieldAddEquiv B hX hk fb σ hσ L hL
    (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk L hL) z))
    (Additive.toMul.injective
      ((Stacks.Groupoids.fieldPointsMulEquiv L (jacobianGrp B hX hk fb σ hσ).X).symm_apply_apply
        q.toMul))

theorem univ_site {S : Scheme.{u}} (hS : B.Contains S) (s : B.obj hS ⟶ B.obj hk)
    (mu : S ⟶ (jacobianGrp B hX hk fb σ hσ).X.left)
    (hmu : mu ≫ (jacobianGrp B hX hk fb σ hσ).X.hom = B.inclusion.map s) :
    ∃ N : (pullback (B.inclusion.map fb) (B.inclusion.map s)).picardGroup,
      ∀ {L : Type u} [Field L] (φ : K →+* L) (hL : B.Contains (Spec (CommRingCat.of L)))
        (x : Spec (CommRingCat.of L) ⟶ S) (hx : x ≫ B.inclusion.map s = Spec.map (CommRingCat.ofHom φ)),
        ∃ hmem : pullbackPicardHom (qxP (B.inclusion.map fb) (B.inclusion.map s) φ x hx) N ∈
            picDegZero (extCurveπ (B.inclusion.map fb) φ),
          ajHom B hX hk fb σ hσ φ hL (Multiplicative.ofAdd ⟨_, hmem⟩) =
            Over.homMk (x ≫ mu) ((Category.assoc _ _ _).trans
              ((congrArg (fun m => x ≫ m) hmu).trans hx)) := by
  let T : BigFppfOver B (Spec (CommRingCat.of K)) hk := Over.mk s
  let mu' : ((Over.post (X := B.obj hk) B.inclusion).obj T) ⟶ (jacobianGrp B hX hk fb σ hσ).X :=
    Over.homMk mu hmu
  let ξ := jacobianHomAddEquiv B hX hk fb σ hσ T (Additive.ofMul mu')
  obtain ⟨N, hN⟩ := surjective_toPicardFunctorHom B hX hk fb σ hσ
    (fun U => Pless.isIso_c_baseChangeProj B hX hk fb U) T ξ.1
  refine ⟨N, ?_⟩
  intro L _ φ hL x hx
  letI := φ.toAlgebra
  let a : fieldObj B hk L hL ⟶ T := Over.homMk (ObjectProperty.homMk x) (by
    apply ObjectProperty.hom_ext; exact hx)
  have hq : baseChangeMap B hX hk fb a = qxP (B.inclusion.map fb) (B.inclusion.map s) φ x hx := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Stacks.PicardFunctor.baseChangeMap, qxP, pullback.lift_fst, pullback.map]
      exact (pullback.lift_fst _ _ _).symm
    · simp only [Stacks.PicardFunctor.baseChangeMap, qxP, pullback.lift_snd, pullback.map]
      exact (pullback.lift_snd _ _ _).symm
  let p : PtsAt (jacobianGrp B hX hk fb σ hσ).X φ := Over.homMk (x ≫ mu) ((Category.assoc _ _ _).trans
    ((congrArg (fun m => x ≫ m) hmu).trans hx))
  have hp : (Over.post (X := B.obj hk) B.inclusion).map a ≫ mu' = p := Over.OverMorphism.ext rfl
  have e3 : toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) (picardMap B hX hk fb a N) =
      (picardFunctor B hX hk fb).map a.op ξ.1 := by
    rw [toPicardFunctorHom_apply, toPicardFunctor_app_naturality, ← toPicardFunctorHom_apply, hN]
    rfl
  have e1 := congrArg Subtype.val (jacobianHomAddEquiv_comp B hX hk fb σ hσ a mu')
  rw [hp] at e1
  have hd := topologicalKrullDim_fieldCurve_le B hX hk fb L hL
  have hW : ((ptsEquiv B hX hk fb σ hσ L hL) (Additive.ofMul p)).1 =
      Stacks.GluePicard.picardModelAddEquiv (baseChange B hX hk fb (fieldObj B hk L hL)).toRingedSpace
        (picardMap B hX hk fb a N) := by
    rw [ptsEquiv_eq]
    show picardFieldAddEquiv B hX hk fb σ hσ L hL
      ((jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk L hL) (Additive.ofMul p)).1) = _
    rw [e1]
    show picardFieldAddEquiv B hX hk fb σ hσ L hL ((picardFunctor B hX hk fb).map a.op ξ.1) = _
    rw [← e3]
    exact picardFieldAddEquiv_toPicardFunctorHom B hX hk fb σ hσ L hL _
  have hy : pullbackPicardHom (qxP (B.inclusion.map fb) (B.inclusion.map s) φ x hx) N =
      picardMap B hX hk fb a N := by
    rw [← hq, KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass]
  let yz := (picDegZeroEquiv (fieldCurve B hX hk fb L hL) hd).symm
    (ptsEquiv B hX hk fb σ hσ L hL (Additive.ofMul p))
  have hyz : yz.1 = picardMap B hX hk fb a N := by
    apply (Stacks.GluePicard.picardModelAddEquiv
      (baseChange B hX hk fb (fieldObj B hk L hL)).toRingedSpace).injective
    rw [← hW]
    exact congrArg Subtype.val ((picDegZeroEquiv (fieldCurve B hX hk fb L hL) hd).apply_symm_apply
      (ptsEquiv B hX hk fb σ hσ L hL (Additive.ofMul p)))
  have hmem : pullbackPicardHom (qxP (B.inclusion.map fb) (B.inclusion.map s) φ x hx) N ∈
      picDegZero (extCurveπ (B.inclusion.map fb) φ) := by
    rw [hy, ← hyz]; exact yz.2
  refine ⟨hmem, ?_⟩
  have hz : picDegZeroEquiv (fieldCurve B hX hk fb L hL) hd ⟨_, hmem⟩ =
      ptsEquiv B hX hk fb σ hσ L hL (Additive.ofMul p) :=
    Subtype.ext (by
      show Stacks.GluePicard.picardModelAddEquiv _ _ = _
      exact (congrArg (Stacks.GluePicard.picardModelAddEquiv
        (baseChange B hX hk fb (fieldObj B hk L hL)).toRingedSpace) hy).trans hW.symm)
  show Additive.toMul ((ptsEquiv B hX hk fb σ hσ L hL).symm
    (picDegZeroEquiv (fieldCurve B hX hk fb L hL) hd ⟨_, hmem⟩)) = p
  rw [hz]
  simp

/-- The `CurveAJ` of a pointed curve, from its Jacobian. -/
def curveAJPt (hJ : IsAbelianVariety K (jacobianGrp B hX hk fb σ hσ).X)
    (hcont : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L))) : CurveAJ (B.inclusion.map fb) where
  J := (jacobianGrp B hX hk fb σ hσ).X
  grp := inferInstance
  comm := isCommMonObj_of_isProper_of_geometricallyIntegral _
  abelian := hJ
  aj := fun {L} _ φ hφ => ajHom B hX hk fb σ hσ φ (hcont φ hφ)
  aj_injective := fun {L} _ φ hφ x y hxy =>
    Multiplicative.toAdd.injective ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).injective
      (Additive.toMul.injective hxy))
  aj_surjective := fun {L} _ φ hφ _ y =>
    ⟨Multiplicative.ofAdd ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).symm (Additive.ofMul y)),
      by
        change Additive.toMul (ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)
          ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).symm (Additive.ofMul y))) = y
        rw [AddEquiv.apply_symm_apply]; rfl⟩
  aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx =>
    ajEquiv_natural B hX hk fb σ hσ φ ρ φ' h (hcont φ hφ) (hcont φ' hφ') g hg1 hg2 x x' hx

end Univ


end KLOS.Neron.Spec.Pointed

namespace KLOS.Neron.Spec

open Pointed

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- **The pointed Jacobian `CurveAJ`, with its universal line bundle**: for a smooth projective
geometrically connected curve `C/K` with a `K`-point there is `G : CurveAJ f` such that every
`K`-morphism `μ : S → G.J` from a finite type `K`-scheme `S` is classified by a line bundle `N` on
`C ×_K S`: for each field point `x` of `S`, `x^*N` has degree `0` and Abel–Jacobi image `μ(x)`. -/
theorem exists_curveAJ_univ_of_point (f : C ⟶ Spec (CommRingCat.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f)
    (σ : Spec (CommRingCat.of K) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ G : CurveAJ f, ∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K))
      [LocallyOfFiniteType s] [QuasiCompact s] (mu : S ⟶ G.J.left) (hmu : mu ≫ G.J.hom = s),
      ∃ N : (pullback f s).picardGroup,
        ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ) (x : Spec (CommRingCat.of L) ⟶ S)
          (hx : x ≫ s = Spec.map (CommRingCat.ofHom φ)),
          ∃ hmem : pullbackPicardHom (qxP f s φ x hx) N ∈ picDegZero (extCurveπ f φ),
            G.aj φ hφ (Multiplicative.ofAdd ⟨_, hmem⟩) =
              Over.homMk (x ≫ mu) ((Category.assoc _ _ _).trans
                ((congrArg (fun m => x ≫ m) hmu).trans hx)) := by
  classical
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances K C f h1 h2 h3
  obtain ⟨B, hX, hk, fb, rfl⟩ := KLOS.MordellWeil.Jacobian.exists_bigFppfSite_data f
  haveI := KLOS.MordellWeil.Jacobian.isRepresentable_picardFunctor B hX hk fb
  obtain ⟨p1, p2, p3⟩ := KLOS.MordellWeil.Jacobian.picardDegreeZero_proper_smooth_integral
    B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ p1 p2 p3
  have hJ : IsAbelianVariety K (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety K
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  have hcont : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L)) := fun {L} _ φ hφ => by
    letI := φ.toAlgebra
    haveI : Algebra.EssFiniteType K L := hφ
    exact contains_spec_of_essFiniteType B hk L
  refine ⟨curveAJPt B hX hk fb σ hσ hJ hcont, ?_⟩
  intro S s _ _ mu hmu
  have hS : B.Contains S :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact s) hk
  obtain ⟨s', rfl⟩ : ∃ s' : B.obj hS ⟶ B.obj hk, B.inclusion.map s' = s :=
    ⟨B.inclusion.preimage (X := B.obj hS) (Y := B.obj hk) s, B.inclusion.map_preimage _⟩
  obtain ⟨N, hN⟩ := univ_site B hX hk fb σ hσ hS s' mu hmu
  exact ⟨N, fun φ hφ x hx => hN φ (hcont φ hφ) x hx⟩

end KLOS.Neron.Spec

end
