module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspFourierBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.LpPointwiseIdentification
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierPartialNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspSmoothBand
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus OriginalCuspBesselSeries
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- Actual symmetric Bessel polynomials converge pointwise to the proved smooth synthesis. -/
theorem tendsto_polynomial {p : ℝ × ℝ} (hp : 0 < p.2) :
    Filter.Tendsto (fun N : ℕ => polynomial χ u lam he i hs (Finset.Icc (-(N:ℤ)) (N:ℤ)) p)
      Filter.atTop (𝓝 (OriginalCuspBesselSmooth.function χ u lam he i hs p)) := by
  have h := (FourierBesselSmoothSynthesis.summable_norm_seriesJet
    (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he i hs) 0 0 hp).of_norm
  have hh : Summable (fun n : ℤ => profile χ u lam he i hs n p.2 * CuspFourierPhase.phase n p.1) :=
    h.congr (fun n => OriginalCuspBesselSmooth.weightedJet_eq_profile_phase χ u lam he i hs hp n)
  rw [OriginalCuspBesselSmooth.function_eq_tsum χ u lam he i hs hp]
  exact FourierPartialNorm.symmetric_hasSum hh.hasSum

/-- The derived smooth synthesis is the ORIGINAL L² cusp pullback almost everywhere on every weighted band. -/
theorem weighted_ae (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pull (q := q) (representative χ u.val) (RationalCuspAtlas.matrix i) =ᵐ[CuspWeightedBand.band a b]
      OriginalCuspBesselSmooth.function χ u lam he i hs := by
  have hp : ∀ᵐ p ∂CuspWeightedBand.band a b, 0 < p.2 := by
    rw [CuspWeightedBand.band_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((CuspBandMeasure.ae_band a b).mono fun p hp => ha.trans_le hp.2.1)
  exact LpPointwiseIdentification.ae_eq
    (fun N => OriginalCuspFourierBessel.polynomial_memLp χ u lam he i hs hc ha hab
      (Finset.Icc (-(N:ℤ)) (N:ℤ)))
    (CuspWeightedBand.memLp_pull χ u.val (RationalCuspAtlas.matrix i) ha hab)
    (OriginalCuspFourierBessel.tendsto_L2 χ u lam he i hs hc ha hab)
    (hp.mono fun p hp => tendsto_polynomial χ u lam he i hs hp)

/-- Positive band density also gives equality for the actual unweighted coordinate measure. -/
theorem band_ae (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pull (q := q) (representative χ u.val) (RationalCuspAtlas.matrix i) =ᵐ[CuspBandMeasure.bandMeasure a b]
      OriginalCuspBesselSmooth.function χ u lam he i hs := by
  have hd : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2)) (CuspBandMeasure.bandMeasure a b) := by
    fun_prop
  have hn : ∀ᵐ p ∂CuspBandMeasure.bandMeasure a b, ENNReal.ofReal (1/p.2^2) ≠ 0 := by
    filter_upwards [CuspBandMeasure.ae_band a b] with p hp
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (sq_pos_of_pos (ha.trans_le hp.2.1)))).ne'
  have h := weighted_ae χ u lam he i hs hc ha hab
  rw [CuspWeightedBand.band_eq_withDensity] at h
  exact (withDensity_absolutelyContinuous' hd hn).ae_le h

/-- Exhaustion of the full positive-height normalized strip retains the actual original pullback. -/
theorem strip_ae (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    pull (q := q) (representative χ u.val) (RationalCuspAtlas.matrix i)
      =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ))]
        OriginalCuspBesselSmooth.function χ u lam he i hs := by
  unfold Filter.EventuallyEq
  rw [← PositiveHeightExhaustion.iUnion_eq,Set.prod_iUnion,ae_restrict_iUnion_iff]
  intro n
  have h := band_ae χ u lam he i hs hc (PositiveHeightExhaustion.lower_pos n)
    (PositiveHeightExhaustion.lower_le_upper n)
  simpa only [CuspBandMeasure.bandMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,Filter.EventuallyEq] using h

end DirichletWeylBound.OriginalCuspSmoothBand
