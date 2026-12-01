module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSmallBandMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselPolynomialCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.OriginalInfinityCoefficientGrowth

open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction CuspFourierMode
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus OriginalHeckeCoefficients BesselKSpatialJets
open FourierBesselCoefficientBounds
open scoped ENNReal
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)

/-- Exact quantitative band bound for the original chosen K coefficient, via its actual AE mode. -/
theorem band_mass_le {a : ℝ} (ha : 0 < a) (n : ℤ) (hn : n≠0) :
    bandMass (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he n)
      (FourierBesselSpatialJets.frequency n) a ≤
        (1/a^2) * (massConstant (q := q) (b := 2*a) (1 : KloostermanCosets.SL2) ha * ‖u.val‖^2) := by
  let M : ℝ := (1/a^2) * (massConstant (q := q) (b := 2*a) (1 : KloostermanCosets.SL2) ha * ‖u.val‖^2)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (mul_nonneg (massConstant_nonneg _ ha) (sq_nonneg _))
  have hA : 0 < FourierBesselSpatialJets.frequency n := FourierBesselSpatialJets.frequency_pos hn
  let g (y : ℝ) := ‖coefficient χ u lam he n *
    radial (Complex.sqrt (1/4-(lam:ℂ))) (FourierBesselSpatialJets.frequency n) y‖^2/y^2
  have hcont : ContinuousOn g (Set.Icc a (2*a)) := by
    have hr : ContinuousOn (radial (Complex.sqrt (1/4-(lam:ℂ))) (FourierBesselSpatialJets.frequency n))
        (Set.Icc a (2*a)) :=
      fun y hy => (hasDerivAt_radial _ hA (ha.trans_le hy.1)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hr).norm.pow 2).div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero _ (ne_of_gt (ha.trans_le hy.1)))
  have hg : IntegrableOn g (Set.Icc a (2*a)) := hcont.integrableOn_Icc
  have heq : g =ᵐ[volume.restrict (Set.Icc a (2*a))]
      (fun y => ‖mode χ u.val (1 : KloostermanCosets.SL2) n y‖^2/y^2) := by
    filter_upwards [(coefficient_spec χ u lam he n hn).filter_mono
      (ae_mono (Measure.restrict_mono (fun y hy => ha.trans_le hy.1) le_rfl)),
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy]
    simp only [g,OriginalPoincareBessel.profile,radial_eq _ _ (ha.trans_le hyI.1),FourierBesselSpatialJets.frequency]
  have hl := OriginalCuspBesselMass.mode_mass_le χ u.val (1 : KloostermanCosets.SL2) ha
    (by linarith : a ≤ 2*a) n
  have hh : ENNReal.ofReal (∫ y in a..2*a, g y) = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal (g y) := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ 2*a),← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun y => by dsimp [g]; positivity))
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  change ENNReal.ofReal (∫ y in a..2*a, g y) ≤ _
  rw [hh]
  apply le_trans ?_ hl
  exact (lintegral_congr_ae (heq.fun_comp ENNReal.ofReal)).le

/-- The actual small-band transporter count gives reciprocal-fourth-power radial mode mass. -/
theorem exists_small_band_mass :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℤ, n≠0 →
      bandMass (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he n)
        (FourierBesselSpatialJets.frequency n) a ≤ M/a^4 := by
  obtain ⟨C,hC,hb⟩ := CuspSmallBandMass.exists_massConstant_bound (q := q) (1 : KloostermanCosets.SL2)
  refine ⟨C*‖u.val‖^2,by positivity,fun a ha ha1 n hn => ?_⟩
  apply (band_mass_le χ u lam he ha n hn).trans
  calc
    _ ≤ (1/a^2)*((C/a^2)*‖u.val‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb a ha ha1) (sq_nonneg _))
        (by positivity)
    _ = _ := by field_simp

/-- Original Laplacian eigenvector K coefficients satisfy a genuine quadratic polynomial bound. -/
theorem exists_quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n≠0 → ‖coefficient χ u lam he n‖ ≤ C*|(n : ℝ)|^2 := by
  obtain ⟨M,hM,hm⟩ := exists_small_band_mass χ u lam he
  exact FourierBesselPolynomialCoefficients.exists_quadratic_bound _ _ hm

/-- A bound at all signed indices, with the true zero-index convention. -/
theorem exists_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      ‖coefficient χ u lam he n‖ ≤ C*|(n : ℝ)|^2 := by
  obtain ⟨C,hC,hb⟩ := exists_quadratic_bound χ u lam he
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hn : n=0
  · simp [hn,coefficient_zero]
  · exact hb n hn

end DirichletWeylBound.OriginalInfinityCoefficientGrowth
