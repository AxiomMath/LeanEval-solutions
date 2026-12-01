module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspHorizontalEnergy
open Complex MeasureTheory CompactEuclideanGreen CompactQuotientGreen CompactPoincareSeries
open CompactQuotientEnergy CuspScaling CuspSliceDerivatives CuspGradientCovariance
open CuspCoordinateMeasure CuspStripMeasure CuspEndDisjointness CuspChartDomain
open HyperbolicQuotient RationalCuspAtlas
open scoped ENNReal Pointwise ContDiff
variable {q : ℕ} [NeZero q]

/-- Horizontal chart energy is bounded pointwise by the full original hyperbolic energy. -/
theorem horizontal_le (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖deriv (CuspTailEnergy.slice (q := q) F σ y) x‖ ^ 2 ≤
      1 / y ^ 2 * energyDensity F (scaling q σ • UpperHalfPlane.ofComplex (⟨x,y⟩ : ℂ)) := by
  let z : UpperHalfPlane := ⟨⟨x,y⟩,hy⟩
  have hd := (hF.contDiffAt (upper_open.mem_nhds (scaling q σ • z).im_pos)).differentiableAt (by simp)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy, ← scaling_energy F σ z hd,
    deriv_horizontal F hF σ hy x, energyDensity]
  change _ ≤ 1/y^2 * (y^2 * _)
  rw [one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hy.ne')]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The exact horizontal slice integral is a genuine nonnegative integral. -/
theorem slice_energy_lintegral (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (CuspTailEnergy.energyDensity (q := q) F σ y) =
      ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖deriv (CuspTailEnergy.slice (q := q) F σ y) x‖^2) := by
  have hc := (smooth_slice (q := q) F hF σ hy).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hi : IntegrableOn (fun x => ‖deriv (CuspTailEnergy.slice (q := q) F σ y) x‖ ^ 2) (Set.Ico (0:ℝ) 1) :=
    (hc.continuous_deriv_one.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  congr 1
  rw [integral_Ico_eq_integral_Ioc]
  exact intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)

/-- Actual chart horizontal energy is a bounded restriction of original full energy. -/
theorem tailEnergy_le_scaled (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {Y : ℝ} (hY : 0 ≤ Y) :
    CuspTailEnergy.tailEnergy (q := q) F σ Y ≤
      ∫⁻ z in scaling q σ • strip Y, ENNReal.ofReal (energyDensity F z) := by
  change _ ≤ ∫⁻ z in (fun z : UpperHalfPlane => scaling q σ • z) '' strip Y, _
  rw [← (scaling_measurePreserving (q := q) σ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (scaling q σ))]
  have hm : Measurable (fun z : UpperHalfPlane => ENNReal.ofReal (energyDensity F (scaling q σ • z))) := by
    simpa only [Function.comp_apply] using ((measurable_energy F hF).comp (measurable_const_smul (scaling q σ))).ennreal_ofReal
  rw [strip_lintegral _ hm hY]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [slice_energy_lintegral F hF σ (hY.trans_lt hy)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/y^2)]
  exact ENNReal.ofReal_le_ofReal (horizontal_le F hF σ (hY.trans_lt hy) x)

/-- Summing all genuine normalized cusp charts costs no multiplicity or width factor. -/
theorem sum_tailEnergy_le (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (F : UpperHalfPlane → ℂ) (hF : ContDiffOn ℝ ∞ (coord F) upper)
    (ha : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ i : Orbits q, CuspTailEnergy.tailEnergy (q := q) F (matrix i) Y) ≤
      ∫⁻ z in gamma0Domain q, ENNReal.ofReal (energyDensity F z) := by
  calc
    _ ≤ ∑ i : Orbits q, ∫⁻ z in scaling q (matrix i) • strip Y,
        ENNReal.ofReal (energyDensity F z) :=
      Finset.sum_le_sum (fun i _ => tailEnergy_le_scaled F hF (matrix i) (zero_le_one.trans hY))
    _ = ∫⁻ z in charts q Y, ENNReal.ofReal (energyDensity F z) := by
      rw [charts, lintegral_iUnion (fun i => scaled_strip_measurable (matrix i) Y)
        (charts_pairwise hY), tsum_fintype]
    _ = ∫⁻ z in gamma0Domain q ∩ CuspCompactCore.ends (q := q) Y,
        ENNReal.ofReal (energyDensity F z) := by
      apply (tail_lintegral_eq hY _ _).symm
      intro g z
      rw [energy_invariant ρ hρ F (hF.of_le (by simp)) ha]
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left

end DirichletWeylBound.CuspHorizontalEnergy
