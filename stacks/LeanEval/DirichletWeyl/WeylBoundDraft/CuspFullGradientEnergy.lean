module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspGradientNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFullGradientEnergy
open MeasureTheory CuspStripMeasure CuspScaling CuspEndDisjointness CuspCoordinateMeasure CuspChartDomain
open CompactEuclideanGreen CompactQuotientEnergyCoordinates CompactQuotientEnergy CompactQuotientGreen CompactPoincareSeries
open CuspGradientCovariance RationalCuspAtlas HyperbolicQuotient WeightedGradientL2 WeightedCompactPoincare
open scoped ENNReal Pointwise ContDiff
variable {q : ℕ} [NeZero q]

/-- The actual sum of horizontal and vertical squared derivatives in a normalized cusp chart. -/
def fullTailEnergy (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2) (Y : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Set.Ioi Y, ∫⁻ x in Set.Ico (0:ℝ) 1,
    ENNReal.ofReal (flatEnergy (fun z => F (scaling q σ • z)) (⟨x,y⟩ : ℂ))

/-- Exact Möbius change of variables for BOTH chart-gradient components. -/
theorem fullTailEnergy_eq_scaled (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {Y : ℝ} (hY : 0 ≤ Y) :
    fullTailEnergy (q := q) F σ Y =
      ∫⁻ z in scaling q σ • strip Y, ENNReal.ofReal (energyDensity F z) := by
  change _ = ∫⁻ z in (fun z : UpperHalfPlane => scaling q σ • z) '' strip Y, _
  rw [← (scaling_measurePreserving (q := q) σ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (scaling q σ))]
  have hm : Measurable (fun z : UpperHalfPlane => ENNReal.ofReal (energyDensity F (scaling q σ • z))) := by
    simpa only [Function.comp_apply] using! ((measurable_energy F hF).comp (measurable_const_smul (scaling q σ))).ennreal_ofReal
  rw [strip_lintegral _ hm hY]
  unfold fullTailEnergy
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  apply lintegral_congr
  intro x
  have hyp : 0 < y := hY.trans_lt hy
  let z : UpperHalfPlane := ⟨⟨x,y⟩,hyp⟩
  have hd := (hF.contDiffAt (upper_open.mem_nhds (scaling q σ • z).im_pos)).differentiableAt (by simp)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hyp,
    ← scaling_energy F σ z hd, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/y^2)]
  congr 1
  change flatEnergy (fun w => F (scaling q σ • w)) (⟨x,y⟩ : ℂ) =
    1/y^2 * (y^2 * flatEnergy (fun w => F (scaling q σ • w)) (⟨x,y⟩ : ℂ))
  rw [one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hyp.ne')]

/-- Summing both components in every genuine chart gives exactly the original tail energy. -/
theorem sum_fullTailEnergy (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (F : UpperHalfPlane → ℂ) (hF : ContDiffOn ℝ ∞ (coord F) upper)
    (ha : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ i : Orbits q, fullTailEnergy (q := q) F (matrix i) Y) =
      ∫⁻ z in gamma0Domain q ∩ CuspCompactCore.ends (q := q) Y,
        ENNReal.ofReal (energyDensity F z) := by
  simp_rw [fullTailEnergy_eq_scaled F hF _ (zero_le_one.trans hY)]
  rw [tail_lintegral_eq hY _ (fun g z => by
    rw [energy_invariant ρ hρ F (hF.of_le (by simp)) ha])]
  rw [charts, lintegral_iUnion (fun i => CuspStripMeasure.scaled_strip_measurable (matrix i) Y)
    (charts_pairwise hY), tsum_fintype]

/-- The full horizontal/vertical chart energy is a bounded restriction of the original dxdy gradient. -/
theorem sum_fullTailEnergy_le_norm (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ : SmoothSeed) {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ i : Orbits q, fullTailEnergy (q := q) (wseries ρ φ.val) (matrix i) Y) ≤
      ENNReal.ofReal (‖gradient ρ hρ φ‖ ^ 2) := by
  rw [sum_fullTailEnergy ρ hρ _ (contDiffOn_wchart ρ φ.property.1 φ.property.2)
    (wseries_smul ρ φ.val) hY, ← CuspGradientNorm.energy_lintegral]
  exact lintegral_mono_set Set.inter_subset_left

end DirichletWeylBound.CuspFullGradientEnergy
