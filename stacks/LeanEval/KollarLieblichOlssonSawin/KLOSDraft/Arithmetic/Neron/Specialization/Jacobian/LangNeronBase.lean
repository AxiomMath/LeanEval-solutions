module

public import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Separated
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Criterion

set_option maxSynthPendingDepth 3

/-!
# Base-change hypotheses for the Lang–Néron step

Auxiliary results for the Lang–Néron descent over `Spec k[X]_f`: injectivity of generic-point
evaluation of sections of an abelian scheme, the fact that the fibres of a `Setting` satisfy the
hypotheses of `pic_fg_of_curve`, and essential finite type over `ℚ` of the fraction field of
`k[X]_f`. See BLUEPRINT-LangNeron.md.

## Main results
* `KLOS.Neron.Spec.ofSection_injective_fractionRing` : sections of an abelian scheme over a
  domain inject into points over the fraction field.
* `KLOS.Neron.Spec.baseFibre_hyps` : fibres of a `Setting` are smooth, projective, of relative
  dimension one with geometrically connected fibres.
* `KLOS.Neron.Spec.essFiniteType_fractionRing_away` : `FractionRing k[X]_f` is essentially of
  finite type over `ℚ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u
namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A] {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

instance isDominant_specMap_fractionRing [IsDomain A] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) := by
  exact Scheme.Modules.specMap_fraction_isDominant A (FractionRing A)

theorem ofSection_injective_fractionRing [IsDomain A] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] [IsAbelianScheme J] :
    Function.Injective (PtsAt.ofSection J (algebraMap A (FractionRing A))) := by
  intro s t hst
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ s.left =
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ t.left := by
    have := congrArg CategoryTheory.Over.Hom.left hst
    simpa [PtsAt.ofSection] using this
  haveI : IsReduced (𝟙_ (Over (Spec (CommRingCat.of A)))).left :=
    (inferInstance : IsReduced (Spec (CommRingCat.of A)))
  refine Over.OverMorphism.ext ?_
  refine ext_of_isDominant_of_isSeparated J.hom (by simp) _ h1

/-- The fibre `T_ψ → Spec L` satisfies the hypotheses of `pic_fg_of_curve` (base change of `Setting`). -/
theorem baseFibre_hyps (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    {L : Type u} [Field L] (ψ : Localization.Away f →+* L) :
    SmoothOfRelativeDimension 1 (baseFibreπ c π ψ) ∧ IsProjectiveMorphism (baseFibreπ c π ψ) ∧
      GeomConnectedFibres (baseFibreπ c π ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · haveI := h.smooth
    exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  · exact h.projective.baseChange _
  · intro M _ y
    haveI : ConnectedSpace ((pullback π (y ≫ (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)) : Scheme.{u}) : Type u) :=
      h.connected M _
    let e := Scheme.homeoOfIso (pullbackLeftPullbackSndIso π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) y)
    exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous

theorem essFiniteType_fractionRing_away [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (f : k[X]) :
    Algebra.EssFiniteType ℚ (FractionRing (Localization.Away f)) := by
  haveI : Algebra.EssFiniteType k (Localization.Away f) :=
    Algebra.EssFiniteType.comp k k[X] _
  haveI : Algebra.EssFiniteType (Localization.Away f) (FractionRing (Localization.Away f)) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Localization.Away f))
  haveI := Algebra.EssFiniteType.comp k (Localization.Away f) (FractionRing (Localization.Away f))
  exact Algebra.EssFiniteType.comp ℚ k _

end KLOS.Neron.Spec
end
