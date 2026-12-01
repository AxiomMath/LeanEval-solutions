module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCompactMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCompactCoordinates
open MeasureTheory HyperbolicQuotient CompactOrbitMass WeightedCompactPoincare CompactQuotientL2
open CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientEnergy CompactQuotientEnergyCoordinates WeightedGradientL2
open Complex
open scoped ENNReal ContDiff

/-- Exact conversion of flat compact mass into hyperbolic mass, retaining y². -/
theorem flat_lintegral_eq (f : UpperHalfPlane → ℝ≥0∞) (hf : Measurable f)
    {K : Set UpperHalfPlane} (hK : MeasurableSet K) :
    (∫⁻ w : ℂ in UpperHalfPlane.coe '' K, f (UpperHalfPlane.ofComplex w)) =
      ∫⁻ z in K, ENNReal.ofReal (z.im^2) * f z := by
  rw [CuspCoordinateMeasure.hyperbolic_lintegral
    (fun z : UpperHalfPlane => ENNReal.ofReal (z.im^2) * f z)
    ((UpperHalfPlane.continuous_im.measurable.pow_const 2).ennreal_ofReal.mul hf) K hK]
  apply setLIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hK)
  rintro w ⟨z,hz,rfl⟩
  simp only [UpperHalfPlane.ofComplex_apply]
  change f z = ENNReal.ofReal (1/z.im^2) * (ENNReal.ofReal (z.im^2) * f z)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/z.im^2)]
  have he : 1 / z.im^2 * z.im^2 = 1 := by field_simp
  rw [he, ENNReal.ofReal_one, one_mul]

/-- The height factor is uniformly bounded on a fixed compact chart. -/
theorem flat_lintegral_le (f : UpperHalfPlane → ℝ≥0∞) (hf : Measurable f)
    {K : Set UpperHalfPlane} (hK : MeasurableSet K) {b : ℝ} (_hb : 0 ≤ b)
    (hheight : ∀ z ∈ K, z.im ≤ b) :
    (∫⁻ w : ℂ in UpperHalfPlane.coe '' K, f (UpperHalfPlane.ofComplex w)) ≤
      ENNReal.ofReal (b^2) * ∫⁻ z in K, f z := by
  rw [flat_lintegral_eq f hf hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hK
  intro z hz
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ z.im_pos.le (hheight z hz) 2

variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Fixed compact flat value mass is bounded by the original quotient norm. -/
theorem value_le (K : Set UpperHalfPlane) (hK : IsCompact K) {b : ℝ} (hb : 0 ≤ b)
    (hheight : ∀ z ∈ K, z.im ≤ b) (φ : SmoothSeed) :
    (∫⁻ w : ℂ in UpperHalfPlane.coe '' K,
      ENNReal.ofReal (‖coord (wseries ρ φ.val) w‖^2)) ≤
      ENNReal.ofReal (b^2) * (transporters (q := q) K hK).card *
        ENNReal.ofReal (‖value ρ hρ φ‖^2) := by
  have hm := ((continuous_wseries ρ φ.property.1 φ.property.2.continuous).measurable.norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ENNReal.ofReal (b^2) * ∫⁻ z in K, ENNReal.ofReal (‖wseries ρ φ.val z‖^2) :=
      flat_lintegral_le _ hm hK.isClosed.measurableSet hb hheight
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul' le_rfl (LocalCompactMass.value_le ρ hρ K hK φ)

/-- The actual full flat gradient mass has no residual density factor. -/
theorem energy_le (K : Set UpperHalfPlane) (hK : IsCompact K) (φ : SmoothSeed) :
    (∫⁻ w : ℂ in UpperHalfPlane.coe '' K,
      ENNReal.ofReal (flatEnergy (wseries ρ φ.val) w)) ≤
      (transporters (q := q) K hK).card * ENNReal.ofReal (‖gradient ρ hρ φ‖^2) := by
  let F := wseries ρ φ.val
  have hd (v : ℂ) : Continuous (fun z : UpperHalfPlane => D (coord F) v z) :=
    ((smoothOn_D (contDiffOn_wchart ρ φ.property.1 φ.property.2) v).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.im_pos))
  have hm : Measurable (fun z : UpperHalfPlane => ENNReal.ofReal (flatEnergy F z)) :=
    (((hd 1).measurable.norm.pow_const 2).add ((hd I).measurable.norm.pow_const 2)).ennreal_ofReal
  have he : (∫⁻ w : ℂ in UpperHalfPlane.coe '' K, ENNReal.ofReal (flatEnergy F w)) =
      ∫⁻ z in K, ENNReal.ofReal (energyDensity F z) := by
    have hc := flat_lintegral_eq (fun z : UpperHalfPlane => ENNReal.ofReal (flatEnergy F z)) hm
      hK.isClosed.measurableSet
    have heq : (∫⁻ w : ℂ in UpperHalfPlane.coe '' K,
        ENNReal.ofReal (flatEnergy F (UpperHalfPlane.ofComplex w))) =
        ∫⁻ w : ℂ in UpperHalfPlane.coe '' K, ENNReal.ofReal (flatEnergy F w) := by
      apply setLIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hK.isClosed.measurableSet)
      rintro w ⟨z,hz,rfl⟩
      simp only [UpperHalfPlane.ofComplex_apply]
    rw [heq] at hc
    rw [hc]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_mul (sq_nonneg z.im)]
    rfl
  rw [he]
  exact LocalCompactMass.energy_le ρ hρ K hK φ

end DirichletWeylBound.LocalCompactCoordinates
