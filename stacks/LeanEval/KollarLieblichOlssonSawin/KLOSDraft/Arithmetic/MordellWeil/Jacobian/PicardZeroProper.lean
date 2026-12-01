module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.RationalPoints
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponentProper
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Representability
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapBirationalCurve
public import StacksFrontier.AlgebraicGeometry.Picard.PicardSchemeCurveOf
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapSmooth
public import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
public import StacksFrontier.AlgebraicGeometry.Picard.PicardComponents
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardLFT
public import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Separated

set_option maxSynthPendingDepth 3

/-!
# `Pic⁰` of a pointed curve over an arbitrary field: proper, smooth, integral

For a pointed smooth projective geometrically irreducible curve over any field `L` (not only
separably closed) with representable Picard functor, we prove directly (without base change
to `L^sep`) that `Pic⁰` is proper, smooth and integral, from

* `KLOS.MordellWeil.Jacobian.locallyOfFiniteType_picardDegreeComponent_pointed` (**EXTERNAL**,
  true: `Pic_{X/L}` is locally of finite type; `TwistToNormalized` is NOT used since it fails
  over non-closed fields),
* the Abel map `Hilb^d → Pic^d` is smooth and surjective for `d ≥ 2g` (`smooth_abelMap_of_vanishing`,
  valid over any field), and `Hilb^d` is smooth, so `Pic^d` is smooth (Stacks 02K5);
* the rational point `σ` giving a class of degree `g` in `Pic(X)`, hence a rational point of
  `Pic^g`, so `Pic^0 ≅ Pic^g`,
* the Abel map `Hilb^g → Pic^g`, which is surjective over any field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Stacks.PicardFunctor Opposite
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Jacobian

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)


/-- The ideal sheaf of the rational point `σ` of the curve. -/
abbrev sectionIdeal : (B.inclusion.obj (B.obj hX)).IdealSheafData :=
  Scheme.Hom.ker (show Spec (.of L) ⟶ B.inclusion.obj (B.obj hX) from σ)

include σ hσ in
/-- The ideal sheaf of the rational point `σ` is an effective Cartier divisor, and cuts out the
reduced point (adapted from `isEffectiveCartierDivisor_ker_pointOfClosedPoint`, which needs `L`
algebraically closed). -/
theorem isEffectiveCartierDivisor_sectionIdeal :
    Stacks.Divisors.IsEffectiveCartierDivisor (sectionIdeal B hX σ) := by
  have hclosed : IsClosedImmersion σ := isClosedImmersion_of_comp_eq_id _ _ hσ
  have hiso := isIso_subschemeι_ker_comp_of_section (B.inclusion.map fb) σ hσ
  let x : B.inclusion.obj (B.obj hX) := σ (IsLocalRing.closedPoint L)
  have hrange : Set.range σ = {x} := by
    refine Set.range_eq_singleton_iff.2 fun y => ?_
    exact congrArg σ (Subsingleton.elim _ _)
  have hx : IsClosed ({x} : Set (B.inclusion.obj (B.obj hX))) :=
    hrange ▸ hclosed.isClosedEmbedding.isClosed_range
  have hsupp : (sectionIdeal B hX σ).support =
      TopologicalSpace.Closeds.closure ({x} : Set (B.inclusion.obj (B.obj hX))) := by
    have h := Scheme.Hom.support_ker σ
    rw [hrange] at h
    exact SetLike.coe_injective h
  have hred : IsReduced (sectionIdeal B hX σ).subscheme :=
    isReduced_of_isOpenImmersion ((sectionIdeal B hX σ).subschemeι ≫ B.inclusion.map fb)
  have heq : sectionIdeal B hX σ = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({x} : Set (B.inclusion.obj (B.obj hX)))) :=
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ hsupp
  rw [heq]
  exact IsCurve.isEffectiveCartierDivisor_vanishingIdeal_closure_singleton L
    (B.inclusion.map fb) hx

include σ hσ in
/-- A rational point gives a class of degree one in `Pic(X)`. -/
theorem exists_picardDegree_eq_one :
    ∃ M : AlgebraicGeometry.schemePicard (B.inclusion.obj (B.obj hX)),
      AlgebraicGeometry.picardDegree L (B.inclusion.map fb)
        (topologicalKrullDim_le_one_of_isCurve B hX hk fb) M = 1 := by
  have hclosed : IsClosedImmersion σ := isClosedImmersion_of_comp_eq_id _ _ hσ
  have hiso := isIso_subschemeι_ker_comp_of_section (B.inclusion.map fb) σ hσ
  haveI := isEffectiveCartierDivisor_sectionIdeal B hX hk fb σ hσ
  have := Stacks.AlgebraicGeometry.isIso_appTop_of_isIso
    ((sectionIdeal B hX σ).subschemeι ≫ B.inclusion.map fb)
  have : IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫
      ((sectionIdeal B hX σ).subschemeι ≫ B.inclusion.map fb).appTop) := inferInstance
  exact ⟨_, AlgebraicGeometry.picardDegree_divisorSchemePicardClass_eq_one L (B.inclusion.map fb)
      (topologicalKrullDim_le_one_of_isCurve B hX hk fb) (sectionIdeal B hX σ)⟩

include σ hσ in
/-- **There is an `L`-rational point of `Pic^d_{X/L}`** (any field): the class of `𝒪(dσ)`. -/
theorem exists_mem_curveDegreeSubfunctor (d : ℕ) :
    ∃ c : (picardFunctor B hX hk fb).obj (op (baseObj B hk)),
      c ∈ (curveDegreeSubfunctor B hX hk fb σ hσ d).obj
        (op (baseObj B hk)) := by
  obtain ⟨M, hM⟩ := exists_picardDegree_eq_one B hX hk fb σ hσ
  refine ⟨picardBaseAddEquiv B hX hk fb σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk fb σ hσ)
    ((Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace).symm
      ((d : ℤ) • M)), fun t => ?_⟩
  change curveFibreDegree B hX hk fb σ hσ (baseOver B hk) _ t = _
  rw [curveFibreDegree_picardBaseAddEquiv_eq_picardDegree, AddEquiv.apply_symm_apply, map_zsmul,
    hM, smul_eq_mul, mul_one]

section Representable

variable [(picardFunctor B hX hk fb).IsRepresentable]

private theorem inclusion_map_left_comp_hom {Y Z : BigFppfOver B (Spec (.of L)) hk} (φ : Y ⟶ Z) :
    B.inclusion.map φ.left ≫ B.inclusion.map Z.hom = B.inclusion.map Y.hom := by
  rw [← Functor.map_comp, Over.w]

include σ hσ in
/-- The Abel map the Abel map `Hilb^g ⟶ Pic^g` is surjective over any field (copy of
`exists_surjective_abelMap_genus`, which carries a spurious `IsSepClosed` hypothesis). -/
theorem exists_surjective_abelMap_genus' :
    ∃ (H : BigFppfOver B (Spec (.of L)) hk)
      (gam : H ⟶ picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))),
      Surjective (B.inclusion.map gam.left) ∧ IsProper (B.inclusion.map H.hom) ∧
        IrreducibleSpace (B.inclusion.obj H.left) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk fb
  refine ⟨H, Stacks.AbelMap.abelMap B hX hk fb
    (isDegreeComponent_curveDegreeSubfunctor B hX hk fb σ hσ (genus (B.inclusion.map fb))) H hH
    (degreeComponentRepresentableBy B hX hk fb σ hσ _),
    Stacks.AbelMap.surjective_abelMap B hX hk fb σ hσ
      (isDegreeComponent_curveDegreeSubfunctor B hX hk fb σ hσ (genus (B.inclusion.map fb))) H hH
      (degreeComponentRepresentableBy B hX hk fb σ hσ _) le_rfl,
    (Stacks.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve L
      (B.inclusion.map fb) _ _ hH).2, ?_⟩
  have := (Stacks.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve L
    (B.inclusion.map fb) _ _ hH).1
  exact inferInstanceAs (IrreducibleSpace (Over.mk (B.inclusion.map H.hom)).left)

include σ hσ in
/-- `Pic^g` is universally closed, quasi-compact and irreducible over any field. -/
theorem universallyClosed_picardSchemeDegreeComponent_genus' :
    UniversallyClosed (B.inclusion.map
        (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).hom) ∧
      CompactSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).left) ∧
      IrreducibleSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).left) := by
  obtain ⟨H, gam, hgam, hHp, hHi⟩ := exists_surjective_abelMap_genus' B hX hk fb σ hσ
  have hw : B.inclusion.map gam.left ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).hom =
      B.inclusion.map H.hom := by
    rw [← Functor.map_comp, Over.w]
  have hUC : UniversallyClosed (B.inclusion.map gam.left ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).hom) := by
    rw [hw]; infer_instance
  haveI : CompactSpace (B.inclusion.obj (B.obj hk)) := inferInstanceAs (CompactSpace (Spec (.of L)))
  haveI : CompactSpace (B.inclusion.obj H.left) :=
    QuasiCompact.compactSpace_of_compactSpace (B.inclusion.map H.hom)
  haveI := hgam
  exact ⟨UniversallyClosed.of_comp_surjective (B.inclusion.map gam.left) _,
    (B.inclusion.map gam.left).surjective.compactSpace (B.inclusion.map gam.left).continuous,
    (B.inclusion.map gam.left).surjective.irreducibleSpace (B.inclusion.map gam.left).continuous⟩

include σ hσ in
/-- `Pic^0 ≅ Pic^g` by translation by the rational point `𝒪(gσ)`. -/
theorem nonempty_picardSchemeDegreeComponent_zero_iso_genus' :
    Nonempty (picardSchemeDegreeComponent B hX hk fb σ hσ 0 ≅
      picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))) := by
  obtain ⟨c, hc⟩ := exists_mem_curveDegreeSubfunctor B hX hk fb σ hσ (genus (B.inclusion.map fb))
  exact ⟨picardSchemeDegreeComponentTranslate B hX hk fb σ hσ c hc 0 _ (zero_add _).symm⟩

include σ hσ in
/-- **`Pic^0` is universally closed, quasi-compact and irreducible over any field.** -/
theorem universallyClosed_picardSchemeDegreeComponent_zero' :
    UniversallyClosed (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) ∧
      CompactSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk fb σ hσ 0).left) ∧
      IrreducibleSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk fb σ hσ 0).left) := by
  obtain ⟨e⟩ := nonempty_picardSchemeDegreeComponent_zero_iso_genus' B hX hk fb σ hσ
  obtain ⟨h1, h2, h3⟩ := universallyClosed_picardSchemeDegreeComponent_genus' B hX hk fb σ hσ
  let e' : B.inclusion.obj (picardSchemeDegreeComponent B hX hk fb σ hσ 0).left ≅
      B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).left :=
    (Over.forget _ ⋙ B.inclusion).mapIso e
  have hw : e'.hom ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk fb σ hσ (genus (B.inclusion.map fb))).hom =
      B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom :=
    inclusion_map_left_comp_hom B hk e.hom
  refine ⟨?_, e'.inv.homeomorph.compactSpace,
    e'.inv.surjective.irreducibleSpace e'.inv.continuous⟩
  rw [← hw]
  infer_instance

include σ hσ in
/-- The degree components of the Picard scheme of a curve over a field are locally of finite type
(descent from `L^sep` via `KLOS.MordellWeil.Jacobian.LFT.locallyOfFiniteType_picardSchemeOver`). -/
theorem locallyOfFiniteType_picardDegreeComponent_pointed (d : ℤ) :
    LocallyOfFiniteType (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ d).hom) := by
  have := KLOS.MordellWeil.Jacobian.LFT.locallyOfFiniteType_picardSchemeOver B hX hk fb σ hσ
  show LocallyOfFiniteType (B.inclusion.map
    (degreeLocusHom B hX hk fb σ hσ d ≫ (picardSchemeOver B hX hk fb).hom))
  rw [Functor.map_comp, inclusion_map_degreeLocusHom]
  infer_instance

include σ hσ in
/-- **`Pic^d` is smooth for `d ≥ 2g`, over any field**, using the smooth surjective Abel map
`Hilb^d → Pic^d`. -/
theorem smooth_picardSchemeDegreeComponent_of_le (d : ℕ) (hd : 2 * genus (B.inclusion.map fb) ≤ d) :
    Smooth (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ d).hom) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme_of_degree B hX hk fb d
  have hvan : Stacks.AbelMap.LargeDegreeVanishing.{u} := fun K _ _ Z fZ _ _ M hM h =>
    AlgebraicGeometry.isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
      (k := K) fZ M hM h
  have := locallyOfFiniteType_picardDegreeComponent_pointed B hX hk fb σ hσ d
  set gam := Stacks.AbelMap.abelMap B hX hk fb
    (isDegreeComponent_curveDegreeSubfunctor B hX hk fb σ hσ d) H hH
    (degreeComponentRepresentableBy B hX hk fb σ hσ d) with hgam
  have hsm : Smooth (B.inclusion.map gam.left) :=
    Stacks.AbelMap.smooth_abelMap_of_vanishing B hX hk fb σ hσ
      (isDegreeComponent_curveDegreeSubfunctor B hX hk fb σ hσ d) H hH
      (degreeComponentRepresentableBy B hX hk fb σ hσ d) hvan (by omega)
  have hsurj : Surjective (B.inclusion.map gam.left) :=
    Stacks.AbelMap.surjective_abelMap B hX hk fb σ hσ
      (isDegreeComponent_curveDegreeSubfunctor B hX hk fb σ hσ d) H hH
      (degreeComponentRepresentableBy B hX hk fb σ hσ d) (by omega)
  have hH' : Smooth (B.inclusion.map H.hom) :=
    (Stacks.Hilbert.Curve.smoothOfRelativeDimension_of_represents (B.inclusion.map fb) _ _ hH).smooth
  have hcomp : Smooth (B.inclusion.map gam.left ≫
      B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ d).hom) := by
    rw [inclusion_map_left_comp_hom B hk]; exact hH'
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth (B.inclusion.map gam.left) _

include σ hσ in
/-- `Pic^0` is smooth, over any field. -/
theorem smooth_picardSchemeDegreeComponent_zero :
    Smooth (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) := by
  set d := 2 * genus (B.inclusion.map fb)
  have hd := smooth_picardSchemeDegreeComponent_of_le B hX hk fb σ hσ d le_rfl
  obtain ⟨c, hc⟩ := exists_mem_curveDegreeSubfunctor B hX hk fb σ hσ d
  obtain ⟨e⟩ : Nonempty (picardSchemeDegreeComponent B hX hk fb σ hσ 0 ≅
      picardSchemeDegreeComponent B hX hk fb σ hσ d) :=
    ⟨picardSchemeDegreeComponentTranslate B hX hk fb σ hσ c hc 0 _ (zero_add _).symm⟩
  have hw := inclusion_map_left_comp_hom B hk e.hom
  have : IsIso (B.inclusion.map e.hom.left) :=
    inferInstanceAs (IsIso ((Over.forget _ ⋙ B.inclusion).mapIso e).hom)
  rw [← hw]
  infer_instance

include σ hσ in
/-- **`Pic⁰` of a pointed curve over any field is proper, smooth and integral**, given the
representability of the Picard functor (and the EXTERNAL local finite type statement above). -/
theorem picardDegreeZero_proper_smooth_integral_aux :
    IsProper (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) ∧
    Smooth (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) ∧
    IsIntegral (B.inclusion.obj (picardSchemeDegreeComponent B hX hk fb σ hσ 0).left) := by
  set J := (jacobianGrp B hX hk fb σ hσ).X
  obtain ⟨hUC, hcpt, hirr⟩ := universallyClosed_picardSchemeDegreeComponent_zero' B hX hk fb σ hσ
  haveI : CompactSpace J.left := hcpt
  haveI : IrreducibleSpace J.left := hirr
  haveI : Smooth J.hom := smooth_picardSchemeDegreeComponent_zero B hX hk fb σ hσ
  haveI : UniversallyClosed J.hom := hUC
  haveI : CompactSpace (Spec (.of L)) := inferInstance
  haveI : QuasiCompact J.hom := (quasiCompact_iff_compactSpace J.hom).2 hcpt
  haveI : J.left.IsSeparated := isSeparated_of_groupScheme_over_field (jacobianGrp B hX hk fb σ hσ)
  haveI : IsSeparated (J.hom ≫ terminal.from _) := by
    rw [Subsingleton.elim (J.hom ≫ terminal.from _) (terminal.from J.left)]
    infer_instance
  haveI : IsSeparated J.hom := IsSeparated.of_comp J.hom (terminal.from _)
  haveI : IsProper J.hom := ⟨⟩
  haveI : IsReduced J.left := isReduced_of_smooth J.hom
  haveI : IsIntegral J.left := isIntegral_of_irreducibleSpace_of_isReduced _
  exact ⟨inferInstanceAs (IsProper J.hom), inferInstanceAs (Smooth J.hom),
    inferInstanceAs (IsIntegral J.left)⟩

end Representable

end KLOS.MordellWeil.Jacobian

end
