module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspGradientNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspGradientCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCompactMass
open MeasureTheory HyperbolicQuotient CompactOrbitMass WeightedCompactPoincare CompactQuotientL2
open CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientEnergy CompactQuotientEnergyCoordinates WeightedGradientL2
open scoped ENNReal ContDiff
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Exact quotient norm identity for the original weighted test value. -/
theorem value_lintegral (φ : SmoothSeed) :
    (∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖wseries ρ φ.val z‖^2)) =
      ENNReal.ofReal (‖value ρ hρ φ‖^2) := by
  rw [← L2MassControl.lintegral_sq_norm (value ρ hρ φ)]
  apply lintegral_congr_ae
  filter_upwards [(wseries_memLp ρ hρ φ.property.1 φ.property.2.continuous).coeFn_toLp]
    with z hz
  exact congrArg (fun w : ℂ => ENNReal.ofReal (‖w‖^2)) hz.symm

/-- Fixed compact value mass is bounded by the genuine finite orbit multiplicity. -/
theorem value_le (K : Set UpperHalfPlane) (hK : IsCompact K) (φ : SmoothSeed) :
    (∫⁻ z in K, ENNReal.ofReal (‖wseries ρ φ.val z‖^2)) ≤
      (transporters (q := q) K hK).card * ENNReal.ofReal (‖value ρ hρ φ‖^2) := by
  rw [← value_lintegral]
  apply compact_lintegral_le K hK
  · exact ((continuous_wseries ρ φ.property.1 φ.property.2.continuous).measurable.norm.pow_const 2).ennreal_ofReal
  · intro g z
    rw [wseries_smul, norm_mul, hρ, one_mul]

/-- Fixed compact full energy uses the ORIGINAL flat-gradient quotient norm. -/
theorem energy_le (K : Set UpperHalfPlane) (hK : IsCompact K) (φ : SmoothSeed) :
    (∫⁻ z in K, ENNReal.ofReal (energyDensity (wseries ρ φ.val) z)) ≤
      (transporters (q := q) K hK).card * ENNReal.ofReal (‖gradient ρ hρ φ‖^2) := by
  rw [← CuspGradientNorm.energy_lintegral]
  apply compact_lintegral_le K hK
  · exact (CuspGradientCovariance.measurable_energy _
      (contDiffOn_wchart ρ φ.property.1 φ.property.2)).ennreal_ofReal
  · intro g z
    rw [CuspGradientCovariance.energy_invariant ρ hρ _
      ((contDiffOn_wchart ρ φ.property.1 φ.property.2).of_le (by simp))
      (wseries_smul ρ φ.val)]

end DirichletWeylBound.LocalCompactMass
