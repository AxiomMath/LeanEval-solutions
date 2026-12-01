module

public import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Separated
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Criterion

set_option maxSynthPendingDepth 3

/-!
# Base-change hypotheses for the general (higher-dimensional base) Lang–Néron step

Variant of `LangNeronBase` for a base `Spec Ab` with `Ab` a finitely generated `k`-algebra
(`IsGBase`): injectivity of generic-point evaluation for abelian schemes over a domain, the fact
that fibres of a `GSetting` satisfy the hypotheses of `pic_fg_of_curve`, and essential finite
type of the fraction field. See BLUEPRINT-LangNeron.md.

## Main results
* `KLOS.Neron.Spec.G.ofSection_injective_fractionRing` : sections of an abelian scheme over a
  domain `A` inject into points over `FractionRing A`.
* `KLOS.Neron.Spec.G.baseFibre_hyps` : each fibre of a `GSetting` is smooth projective of
  relative dimension one with geometrically connected fibres.
* `KLOS.Neron.Spec.G.essFiniteType_fractionRing_away` : the fraction field of `Ab` is
  essentially of finite type over `ℚ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

open KLOS.Descent.Lnt (GSetting)

universe u
namespace KLOS.Neron.Spec.G

variable {A : Type u} [CommRing A] {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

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
theorem baseFibre_hyps (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab)
    {L : Type u} [Field L] (ψ : Ab →+* L) :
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

theorem essFiniteType_fractionRing_away [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (Ab : Type u) [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    [Algebra ℚ (FractionRing Ab)] : Algebra.EssFiniteType ℚ (FractionRing (Ab)) := by
  haveI : Algebra.EssFiniteType k (Ab) := inferInstance
  haveI : Algebra.EssFiniteType (Ab) (FractionRing (Ab)) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Ab))
  haveI := Algebra.EssFiniteType.comp k (Ab) (FractionRing (Ab))
  exact Algebra.EssFiniteType.comp ℚ k _

end KLOS.Neron.Spec.G
end
