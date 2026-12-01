module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspBesselMass
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction CuspFourierMode
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus OriginalCuspBesselSeries BesselKSpatialJets
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Uniform compact weighted mode mass, independent of the integer Fourier frequency. -/
theorem mode_mass_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℤ) :
    (∫⁻ y in Set.Icc a b, ENNReal.ofReal (‖mode χ f σ n y‖^2/y^2)) ≤
      ENNReal.ofReal ((1/a^2) * (massConstant (q := q) (b := b) σ ha * ‖f‖^2)) := by
  calc
    _ ≤ ∫⁻ y in Set.Icc a b, ENNReal.ofReal (1/a^2) * ENNReal.ofReal (‖mode χ f σ n y‖^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/a^2)]
      apply ENNReal.ofReal_le_ofReal
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
        ((sq_le_sq₀ ha.le (ha.le.trans hy.1)).mpr hy.1)
    _ = ENNReal.ofReal (1/a^2) * ∫⁻ y in Set.Icc a b, ENNReal.ofReal (‖mode χ f σ n y‖^2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1/a^2) * ENNReal.ofReal (massConstant (q := q) (b := b) σ ha * ‖f‖^2) :=
      mul_le_mul' le_rfl (mass_mode_le χ f σ n ha hab)
    _ = _ := (ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/a^2)).symm

/-- The original chosen K coefficients have uniformly bounded annular radial mass for every a>0. -/
theorem exists_band_mass (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i)) :
    ∀ a : ℝ, 0 < a → ∃ M : ℝ, ∀ n : ℤ, n ≠ 0 →
      (∫ y in a..2*a, ‖coefficient χ u lam he i hs n *
        radial (Complex.sqrt (1/4-(lam:ℂ))) (2*Real.pi*|(n:ℝ)|) y‖^2/y^2) ≤ M := by
  intro a ha
  let M : ℝ := (1/a^2) * (massConstant (q := q) (b := 2*a) (RationalCuspAtlas.matrix i) ha * ‖u.val‖^2)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (mul_nonneg (massConstant_nonneg _ ha) (sq_nonneg _))
  refine ⟨M,fun n hn => ?_⟩
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hA : 0 < 2*Real.pi*|(n:ℝ)| := mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hnr)
  let g (y : ℝ) := ‖coefficient χ u lam he i hs n *
    radial (Complex.sqrt (1/4-(lam:ℂ))) (2*Real.pi*|(n:ℝ)|) y‖^2/y^2
  have hcont : ContinuousOn g (Set.Icc a (2*a)) := by
    have hr : ContinuousOn (radial (Complex.sqrt (1/4-(lam:ℂ))) (2*Real.pi*|(n:ℝ)|)) (Set.Icc a (2*a)) :=
      fun y hy => (hasDerivAt_radial _ hA (ha.trans_le hy.1)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hr).norm.pow 2).div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero _ (ne_of_gt (ha.trans_le hy.1)))
  have hg : IntegrableOn g (Set.Icc a (2*a)) := hcont.integrableOn_Icc
  have heq : g =ᵐ[volume.restrict (Set.Icc a (2*a))]
      (fun y => ‖mode χ u.val (RationalCuspAtlas.matrix i) n y‖^2/y^2) := by
    filter_upwards [(coefficient_spec χ u lam he i hs n hn).filter_mono
      (ae_mono (Measure.restrict_mono (fun y hy => ha.trans_le hy.1) le_rfl)),
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy]
    simp only [g,profile,radial_eq _ _ (ha.trans_le hyI.1)]
  have hl := mode_mass_le χ u.val (RationalCuspAtlas.matrix i) ha (by linarith : a ≤ 2*a) n
  have hh : ENNReal.ofReal (∫ y in a..2*a, g y) = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal (g y) := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ 2*a),← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun y => by dsimp [g]; positivity))
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  change ENNReal.ofReal (∫ y in a..2*a, g y) ≤ _
  rw [hh]
  apply le_trans ?_ hl
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [heq] with y hy
  rw [hy]

end DirichletWeylBound.OriginalCuspBesselMass
