module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Sheaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.IsoD
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.RepAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DescentAV

set_option maxSynthPendingDepth 3

/-!
# `Pic⁰_{C/K}` is representable (point-free), by descent from the pointed curve `C_{K'}`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K']
  {X' : Scheme.{u}} (hX' : B.Contains X') (hk' : B.Contains (Spec (CommRingCat.of K')))
  (fb' : B.obj hX' ⟶ B.obj hk') (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hk' ⟶ B.obj hk)
  (hg : B.inclusion.map g = Spec.map (CommRingCat.ofHom (algebraMap K K')))
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))
  [IsCurve K' (B.inclusion.map fb')] [GeometricallyIrreducible (B.inclusion.map fb')]
  [Smooth (B.inclusion.map fb')] [IsProper (B.inclusion.map fb')]
  [IsProjectiveVariety K' (B.inclusion.map fb')]
  (σ' : Spec (CommRingCat.of K') ⟶ X') (hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _)
  [(picardFunctor B hX' hk' fb').IsRepresentable]
  (htrans : ∀ (T : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (ξ : (picardFunctor B hX' hk' fb').obj (op T)) (t : (BigFppfOver.toScheme B _ hk').obj T),
    ∃ g, t ∈ curveNormalizedLocus B hX' hk' fb' σ' hσ' T
      ((translate B hX' hk' fb' g).hom.app (op T) ξ))

include hX' hk' fb' p g hg hp σ' hσ' htrans in
/-- **`Pic⁰_{C/K}` is representable** (no rational point on `C` needed). -/
theorem isRepresentable_degZeroFunctor :
    (degZeroFunctor B hX hk fb).IsRepresentable := by
  haveI : Surjective (B.inclusion.map g) := hg ▸ inferInstance
  haveI : Stacks.Morphisms.IsFiniteLocallyFree (B.inclusion.map g) := hg ▸ inferInstance
  haveI : LocallyOfFinitePresentation (B.inclusion.map g) := hg ▸ inferInstance
  obtain ⟨e⟩ := degZeroFunctor_baseChange_iso B hX hk fb hX' hk' fb' p g hg hp σ' hσ'
  have e0 : ((Over.map g).op ⋙ degZeroFunctor B hX hk fb).RepresentableBy
      (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0) :=
    (degreeComponentRepresentableBy B hX' hk' fb' σ' hσ' 0).ofIso e.symm
  exact KLOS.MordellWeil.Jacobian.PicDescent.isRepresentable_of_descent B hk hk' g
    (degZeroFunctor B hX hk fb) (isSheaf_degZeroFunctor B hX hk fb) e0
    (fun n y v hv => exists_isAffineOpen_forall_mem_degreeComponent B hk hX' hk' fb' g σ' hσ' htrans
      n y v hv)

include hX' hk' fb' p g hg hp σ' hσ' htrans in
/-- **(L4) The point-free Jacobian is an abelian variety with the functor of points `Pic⁰_{C/K}`.**
`J` is the representing scheme of `F⁰` (L3), with the group structure of the sub-group-functor
(`GrpObj.ofRepresentableBy`, as for `jacobianGrp`).  Its base change to `K'` represents the
degree-zero functor of the pointed curve, so is `Pic⁰_{C_{K'}/K'}` (Yoneda), an abelian variety (PIC-2:
`isAbelianVariety_picardDegreeZero` and the complete proper/smooth/integral statement); proper
variety and geometric integrality descend along the fpqc cover `Spec K' → Spec K`
(`Descent/FppfLocalOnBase`: `IsProper`, separated, finite type, quasi-compact; reducedness descends
along faithfully flat maps, irreducibility because `|J_{K'}| → |J|` is surjective;
geometric integrality because `K'` embeds in `\bar K` and `J_{\bar K} = (J_{K'})_{\bar K}`). -/
theorem exists_abelianVariety_degZero :
    ∃ (J : Over (Spec (CommRingCat.of K))) (_ : GrpObj J) (_ : IsCommMonObj J)
      (_ : IsAbelianVariety K J)
      (Θ : ∀ T : BigFppfOver B (Spec (CommRingCat.of K)) hk,
        Additive (((Over.post (X := B.obj hk) B.inclusion).obj T) ⟶ J) ≃+
          degZeroSubgroup B hX hk fb T),
      ∀ {T T' : BigFppfOver B (Spec (CommRingCat.of K)) hk} (a : T' ⟶ T)
        (ψ : Additive (((Over.post (X := B.obj hk) B.inclusion).obj T) ⟶ J)),
        (Θ T' (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map a ≫ ψ.toMul))).1 =
          (picardFunctor B hX hk fb).map a.op (Θ T ψ).1 := by
  haveI := isRepresentable_degZeroFunctor B hX hk fb hX' hk' fb' p g hg hp σ' hσ' htrans
  obtain ⟨e⟩ := degZeroFunctor_baseChange_iso B hX hk fb hX' hk' fb' p g hg hp σ' hσ'
  let W := (degZeroFunctor B hX hk fb).reprX
  let rep : (degZeroFunctor B hX hk fb).RepresentableBy W := (degZeroFunctor B hX hk fb).representableBy
  letI : GrpObj (degZeroJ W rep).X := (degZeroJ W rep).grp
  have hAV : IsAbelianVariety K (degZeroJ W rep).X := by
    obtain ⟨h1, h2⟩ := pullback_degZeroJ_props W rep hX' hk' fb' g σ' hσ' e
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))) hg
    haveI : IsAbelianVariety K' (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj K' (degZeroJ W rep).X) :=
      @IsAbelianVariety.mk K' _ (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj K' (degZeroJ W rep).X) _ h1 h2
    exact isAbelianVariety_of_baseChange K' (degZeroJ W rep).X
  refine ⟨(degZeroJ W rep).X, inferInstance, isCommMonObj_of_isProper_of_geometricallyIntegral _,
    hAV, fun T => degZeroJHomAddEquiv W rep T, ?_⟩
  intro T T' a ψ
  exact congrArg Subtype.val (degZeroJHomAddEquiv_comp W rep a ψ.toMul)

end KLOS.Neron.Spec.Pless

end
