module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspBesselSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspFourierBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.LpPointwiseIdentification
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierPartialNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenCuspSmoothBand
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus WeakEigenCuspBesselSeries
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
  (hw : ClassicalSeedEigenEquation.Equation χ f lam)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- Actual symmetric Bessel polynomials converge pointwise to the proved smooth synthesis. -/
theorem tendsto_polynomial {p : ℝ × ℝ} (hp : 0 < p.2) :
    Filter.Tendsto (fun N : ℕ => polynomial χ f lam hw i hs (Finset.Icc (-(N:ℤ)) (N:ℤ)) p)
      Filter.atTop (𝓝 (WeakEigenCuspBesselSmooth.function χ f lam hw i hs p)) := by
  have h := (FourierBesselSmoothSynthesis.summable_norm_seriesJet
    (Complex.sqrt (1/4-(lam:ℂ)))
    (WeakEigenCuspBesselSmooth.coefficient_subexponential χ f lam hw i hs) 0 0 hp).of_norm
  have hh : Summable (fun n : ℤ => profile χ f lam hw i hs n p.2 * CuspFourierPhase.phase n p.1) :=
    h.congr (fun n => WeakEigenCuspBesselSmooth.weightedJet_eq_profile_phase χ f lam hw i hs hp n)
  rw [WeakEigenCuspBesselSmooth.function_eq_tsum χ f lam hw i hs hp]
  exact FourierPartialNorm.symmetric_hasSum hh.hasSum

/-- The derived smooth synthesis is the ORIGINAL L² cusp pullback almost everywhere on every weighted band. -/
theorem weighted_ae (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i) =ᵐ[CuspWeightedBand.band a b]
      WeakEigenCuspBesselSmooth.function χ f lam hw i hs := by
  have hp : ∀ᵐ p ∂CuspWeightedBand.band a b, 0 < p.2 := by
    rw [CuspWeightedBand.band_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((CuspBandMeasure.ae_band a b).mono fun p hp => ha.trans_le hp.2.1)
  exact LpPointwiseIdentification.ae_eq
    (fun N => WeakEigenCuspFourierBessel.polynomial_memLp χ f lam hw i hs hc ha hab
      (Finset.Icc (-(N:ℤ)) (N:ℤ)))
    (CuspWeightedBand.memLp_pull χ f (RationalCuspAtlas.matrix i) ha hab)
    (WeakEigenCuspFourierBessel.tendsto_L2 χ f lam hw i hs hc ha hab)
    (hp.mono fun p hp => tendsto_polynomial χ f lam hw i hs hp)

/-- Positive band density also gives equality for the actual unweighted coordinate measure. -/
theorem band_ae (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i) =ᵐ[CuspBandMeasure.bandMeasure a b]
      WeakEigenCuspBesselSmooth.function χ f lam hw i hs := by
  have hd : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2)) (CuspBandMeasure.bandMeasure a b) := by
    fun_prop
  have hn : ∀ᵐ p ∂CuspBandMeasure.bandMeasure a b, ENNReal.ofReal (1/p.2^2) ≠ 0 := by
    filter_upwards [CuspBandMeasure.ae_band a b] with p hp
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (sq_pos_of_pos (ha.trans_le hp.2.1)))).ne'
  have h := weighted_ae χ f lam hw i hs hc ha hab
  rw [CuspWeightedBand.band_eq_withDensity] at h
  exact (withDensity_absolutelyContinuous' hd hn).ae_le h

/-- Exhaustion of the full positive-height normalized strip retains the actual original pullback. -/
theorem strip_ae (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i)
      =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ))]
        WeakEigenCuspBesselSmooth.function χ f lam hw i hs := by
  unfold Filter.EventuallyEq
  rw [← PositiveHeightExhaustion.iUnion_eq,Set.prod_iUnion,ae_restrict_iUnion_iff]
  intro n
  have h := band_ae χ f lam hw i hs hc (PositiveHeightExhaustion.lower_pos n)
    (PositiveHeightExhaustion.lower_le_upper n)
  simpa only [CuspBandMeasure.bandMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,Filter.EventuallyEq] using h

end DirichletWeylBound.WeakEigenCuspSmoothBand
