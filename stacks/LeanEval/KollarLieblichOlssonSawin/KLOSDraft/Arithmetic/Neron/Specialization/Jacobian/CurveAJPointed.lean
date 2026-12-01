module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PicardDegreeZeroDivisible

set_option maxSynthPendingDepth 3

/-!
# The pointed case of `CurveAJ` (E1) from StacksDraft's Jacobian

For a pointed curve `σ : Spec K → C` and a `BigFppfSite` `B` containing `C`, `Spec K`, and (by
size) every `Spec L` with `L/K` essentially of finite type, the Jacobian `jacobianGrp B …` gives
`J(L) ≃+ Pic⁰(C_L)` natural in `L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Pointed

/-- Every field essentially of finite type over `K` lies in the site containing `Spec K`. -/
theorem contains_spec_of_essFiniteType (B : BigFppfSite.{u}) {K : Type u} [Field K]
    (hk : B.Contains (Spec (CommRingCat.of K))) (L : Type u) [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] : B.Contains (Spec (CommRingCat.of L)) := by
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := K) (S := L)
  haveI : Algebra.FiniteType K (Algebra.adjoin K (s : Set L)) :=
    Subalgebra.fg_iff_finiteType _ |>.1 (Subalgebra.fg_adjoin_finset s)
  have h1 : (Spec (CommRingCat.of (Algebra.adjoin K (s : Set L)))).size < B.cutoff :=
    Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit K _ hk
  exact Scheme.size_Spec_lt_of_isLocalization B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
    (Submonoid.comap (algebraMap (Algebra.adjoin K (s : Set L)) L) (IsUnit.submonoid L)) L h1

section Degree

variable {L : Type u} [Field L] {Z : Scheme.{u}} (s : Z ⟶ Spec (CommRingCat.of L)) [IsProper s]
  (hd : topologicalKrullDim Z ≤ 1)

theorem mem_picDegZero_iff (x : Z.picardGroup) :
    x ∈ picDegZero s ↔ Stacks.Picard.ofSchemeDegree L s hd x = 0 := by
  simp only [picDegZero, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  exact ⟨fun h => h inferInstance hd, fun h _ _ => h⟩

theorem ofSchemeDegree_eq_picardDegree (x : Z.picardGroup) :
    Stacks.Picard.ofSchemeDegree L s hd x = Stacks.Picard.picardDegree s hd x := rfl

variable [IsCurve L s]

/-- `picDegZero s ≃+ Pic⁰(Z)` in StacksDraft's spelling. -/
def picDegZeroEquiv :
    picDegZero s ≃+ AlgebraicGeometry.picardDegreeZero L s hd where
  toFun x := ⟨Stacks.GluePicard.picardModelAddEquiv Z.toRingedSpace x.1,
    (AlgebraicGeometry.mem_picardDegreeZero_iff _ _ _ _).2 (by
      rw [Stacks.Picard.picardDegree_picardModelAddEquiv]
      exact (mem_picDegZero_iff s hd _).1 x.2)⟩
  invFun y := ⟨(Stacks.GluePicard.picardModelAddEquiv Z.toRingedSpace).symm y.1,
    (mem_picDegZero_iff s hd _).2 (by
      show Stacks.Picard.picardDegree s hd _ = 0
      rw [← Stacks.Picard.picardDegree_picardModelAddEquiv, AddEquiv.apply_symm_apply]
      exact (AlgebraicGeometry.mem_picardDegreeZero_iff _ _ _ _).1 y.2)⟩
  left_inv x := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)

end Degree

section Jac

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  (σ : Spec (CommRingCat.of K) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [(picardFunctor B hX hk fb).IsRepresentable]

/-- `J(L) = Hom_K(Spec L, J) ≃+ Pic⁰(C_L)` for a field `L/K` in the site. -/
def ptsEquiv (L : Type u) [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L))) :
    Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) :
        Over (Spec (CommRingCat.of K))) ⟶ (jacobianGrp B hX hk fb σ hσ).X) ≃+
      picardDegreeZero L (fieldCurve B hX hk fb L hL)
        (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) :=
  (Stacks.Groupoids.fieldPointsMulEquiv L (jacobianGrp B hX hk fb σ hσ).X).toAdditive.trans
    (jacobianFieldPointsAddEquiv B hX hk fb σ hσ L hL)

/-- The Abel–Jacobi equivalence `Pic⁰(C_L) ≃+ J(L)` for a field `φ : K → L` in the site. -/
def ajEquiv {L : Type u} [Field L] (φ : K →+* L) (hL : B.Contains (Spec (CommRingCat.of L))) :
    letI := φ.toAlgebra
    picDegZero (extCurveπ (B.inclusion.map fb) φ) ≃+
      Additive (PtsAt (jacobianGrp B hX hk fb σ hσ).X φ) :=
  letI := φ.toAlgebra
  (picDegZeroEquiv (fieldCurve B hX hk fb L hL)
    (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)).trans
    (ptsEquiv B hX hk fb σ hσ L hL).symm

section Natural

variable {L L' : Type u} [Field L] [Field L'] [Algebra K L] [Algebra K L'] (ρ : L →+* L')
  (h : ρ.comp (algebraMap K L) = algebraMap K L') (hL : B.Contains (Spec (CommRingCat.of L)))
  (hL' : B.Contains (Spec (CommRingCat.of L')))

/-- The morphism `Spec L' ⟶ Spec L` of test schemes over `Spec K`. -/
def gSite : fieldObj B hk L' hL' ⟶ fieldObj B hk L hL :=
  Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom ρ))) (by
    apply ObjectProperty.hom_ext
    change Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L'))
    rw [← Spec.map_comp, ← h]
    rfl)

theorem ptsEquiv_natural (p : Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) :
        Over (Spec (CommRingCat.of K))) ⟶ (jacobianGrp B hX hk fb σ hσ).X)) :
    (ptsEquiv B hX hk fb σ hσ L' hL' (Additive.ofMul (PtsAt.map _ ρ h p.toMul))).1 =
      schemePicardPullbackHom (baseChangeMap B hX hk fb (gSite B hk ρ h hL hL'))
        (ptsEquiv B hX hk fb σ hσ L hL p).1 := by
  have key : ∀ (M : Type u) [Field M] [Algebra K M] (hM : B.Contains (Spec (CommRingCat.of M)))
      (q : Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) :
        Over (Spec (CommRingCat.of K))) ⟶ (jacobianGrp B hX hk fb σ hσ).X)),
      ptsEquiv B hX hk fb σ hσ M hM q = degreeZeroFieldAddEquiv B hX hk fb σ hσ M hM
        (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk M hM) q) := by
    intro M _ _ hM q
    simp only [ptsEquiv, jacobianFieldPointsAddEquiv, AddEquiv.trans_apply]
    exact congrArg (fun z => degreeZeroFieldAddEquiv B hX hk fb σ hσ M hM
      (jacobianHomAddEquiv B hX hk fb σ hσ (fieldObj B hk M hM) z))
      (Additive.toMul.injective
        ((Stacks.Groupoids.fieldPointsMulEquiv M (jacobianGrp B hX hk fb σ hσ).X).symm_apply_apply
          q.toMul))
  rw [key L' hL', key L hL]
  have hmap : PtsAt.map (jacobianGrp B hX hk fb σ hσ).X ρ h p.toMul =
      (Over.post (X := B.obj hk) B.inclusion).map (gSite B hk ρ h hL hL') ≫ p.toMul :=
    Over.OverMorphism.ext rfl
  rw [hmap]
  have hc := jacobianHomAddEquiv_comp B hX hk fb σ hσ (gSite B hk ρ h hL hL') p.toMul
  erw [hc]
  exact picardFieldAddEquiv_map B hX hk fb σ hσ L' hL' L hL (gSite B hk ρ h hL hL') _

end Natural

theorem ajEquiv_natural {L L' : Type u} [Field L] [Field L'] (φ : K →+* L) (ρ : L →+* L')
    (φ' : K →+* L') (h : ρ.comp φ = φ') (hL : B.Contains (Spec (CommRingCat.of L)))
    (hL' : B.Contains (Spec (CommRingCat.of L')))
    (g : extCurve (B.inclusion.map fb) φ' ⟶ extCurve (B.inclusion.map fb) φ)
    (hg1 : g ≫ extCurveπ (B.inclusion.map fb) φ =
      extCurveπ (B.inclusion.map fb) φ' ≫ Spec.map (CommRingCat.ofHom ρ))
    (hg2 : g ≫ extCurveι (B.inclusion.map fb) φ = extCurveι (B.inclusion.map fb) φ')
    (x : picDegZero (extCurveπ (B.inclusion.map fb) φ))
    (x' : picDegZero (extCurveπ (B.inclusion.map fb) φ'))
    (hx : pullbackPicardHom g (x : (extCurve (B.inclusion.map fb) φ).picardGroup) = x') :
    ajEquiv B hX hk fb σ hσ φ' hL' x' =
      Additive.ofMul (PtsAt.map (jacobianGrp B hX hk fb σ hσ).X ρ h
        (ajEquiv B hX hk fb σ hσ φ hL x).toMul) := by
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  have hG : Stacks.PicardFunctor.baseChangeMap B hX hk fb (gSite B hk (L := L) (L' := L') ρ h hL hL') = g := by
    refine pullback.hom_ext ?_ ?_
    · erw [hg2]
      simp [Stacks.PicardFunctor.baseChangeMap, extCurveι]
    · erw [hg1]
      simp [Stacks.PicardFunctor.baseChangeMap, gSite, extCurveπ]
  unfold ajEquiv
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  erw [ptsEquiv_natural B hX hk fb σ hσ ρ h hL hL', hG, AddEquiv.apply_symm_apply]
  show Stacks.GluePicard.picardModelAddEquiv _ x'.1 = _
  rw [← hx, KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass]
  exact (schemePicardPullbackHom_picardModelAddEquiv g x.1).symm

/-- `ajEquiv` as a monoid homomorphism `Pic⁰(C_L) → J(L)` (written multiplicatively). -/
def ajHom {L : Type u} [Field L] (φ : K →+* L) (hL : B.Contains (Spec (CommRingCat.of L))) :
    Multiplicative (picDegZero (extCurveπ (B.inclusion.map fb) φ)) →*
      PtsAt (jacobianGrp B hX hk fb σ hσ).X φ where
  toFun x := Additive.toMul (ajEquiv B hX hk fb σ hσ φ hL (Multiplicative.toAdd x))
  map_one' := by
    show Additive.toMul (ajEquiv B hX hk fb σ hσ φ hL 0) = 1
    rw [map_zero]; rfl
  map_mul' x y := by
    show Additive.toMul (ajEquiv B hX hk fb σ hσ φ hL (Multiplicative.toAdd x +
      Multiplicative.toAdd y)) = _
    rw [map_add]; rfl

end Jac

end KLOS.Neron.Spec.Pointed

namespace KLOS.Neron.Spec

open Pointed

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- **E1 (proved).  The pointed case**: a smooth projective geometrically connected curve with a
`K`-point has `CurveAJ`, with `J = Pic⁰_{C/K}` the Jacobian of StacksDraft
(`Stacks.PicardFunctor.jacobianGrp`).  Depends on the two EXTERNAL lemmas of
`KLOS.MordellWeil.Jacobian` (representability of the Picard functor, and `Pic⁰` proper smooth
integral over a non-closed field). -/
theorem exists_curveAJ_of_point (f : C ⟶ Spec (CommRingCat.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f)
    (σ : Spec (CommRingCat.of K) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    Nonempty (CurveAJ f) := by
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
  refine ⟨{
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
      ajEquiv_natural B hX hk fb σ hσ φ ρ φ' h (hcont φ hφ) (hcont φ' hφ') g hg1 hg2 x x' hx }⟩

end KLOS.Neron.Spec

end
