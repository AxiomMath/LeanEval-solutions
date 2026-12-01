module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedGradientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspGradientNorm
open MeasureTheory HyperbolicQuotient CompactQuotientEnergyCoordinates CompactQuotientEnergy
open CompactPoincareSeries CompactQuotientGreen WeightedCompactPoincare WeightedGradientL2
open scoped ENNReal
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
include hρ

/-- The original flat gradient squared density is integrable. -/
theorem flat_integrable (φ : SmoothSeed) :
    Integrable (flatEnergy (wseries ρ φ.val)) (flatMeasure q) := by
  exact ((memLp_two_iff_integrable_sq_norm (derivatives_memLp ρ hρ φ).1.aestronglyMeasurable).mp
    (derivatives_memLp ρ hρ φ).1).add
    ((memLp_two_iff_integrable_sq_norm (derivatives_memLp ρ hρ φ).2.aestronglyMeasurable).mp
      (derivatives_memLp ρ hρ φ).2)

/-- The exact original dxdy gradient norm, without a hidden chart or width factor. -/
theorem flat_integral (φ : SmoothSeed) :
    (∫ w, flatEnergy (wseries ρ φ.val) w ∂flatMeasure q) = ‖gradient ρ hρ φ‖ ^ 2 := by
  have he := gradient_inner ρ hρ φ φ
  rw [show WeightedQuotientEnergy.flatPair (wseries ρ φ.val) (wseries ρ φ.val) =
    (fun w => (flatEnergy (wseries ρ φ.val) w : ℂ)) from funext (flatPair_self _)] at he
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, flatMeasure] using! he.symm

/-- Hyperbolic energy integrability is transported through the genuine density cancellation. -/
theorem energy_integrable (φ : SmoothSeed) :
    IntegrableOn (energyDensity (wseries ρ φ.val)) (gamma0Domain q) := by
  have hi := (integrableOn_height_sq_iff
    (fun w => (flatEnergy (wseries ρ φ.val) w : ℂ)) (measurableSet_gamma0Domain q)).mpr
      (Complex.ofRealCLM.integrable_comp (flat_integrable ρ hρ φ))
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.ofReal_re,
    energyDensity, flatEnergy] using! hi.re

/-- The actual quotient hyperbolic energy equals the original flat-gradient norm squared. -/
theorem energy_integral (φ : SmoothSeed) :
    (∫ z in gamma0Domain q, energyDensity (wseries ρ φ.val) z) = ‖gradient ρ hρ φ‖ ^ 2 := by
  have he := integral_height_sq_on (fun w => (flatEnergy (wseries ρ φ.val) w : ℂ))
    (measurableSet_gamma0Domain q)
  have hc : (fun z : UpperHalfPlane => (z.im : ℂ)^2 * (flatEnergy (wseries ρ φ.val) z : ℂ)) =
      (fun z => (energyDensity (wseries ρ φ.val) z : ℂ)) := by
    funext z
    simp only [energyDensity, flatEnergy, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hc, integral_complex_ofReal, integral_complex_ofReal] at he
  exact (Complex.ofReal_injective he).trans (flat_integral ρ hρ φ)

/-- Nonnegative integral form of the exact gradient norm identity. -/
theorem energy_lintegral (φ : SmoothSeed) :
    (∫⁻ z in gamma0Domain q, ENNReal.ofReal (energyDensity (wseries ρ φ.val) z)) =
      ENNReal.ofReal (‖gradient ρ hρ φ‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (energy_integrable ρ hρ φ)
    (Filter.Eventually.of_forall (fun z => by unfold energyDensity; positivity)),
    energy_integral]

/-- Every cusp-chart horizontal gradient is a bounded part of the ORIGINAL dxdy gradient. -/
theorem sum_tailEnergy_le_norm [NeZero q] (φ : SmoothSeed) {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ i : RationalCuspAtlas.Orbits q,
      CuspTailEnergy.tailEnergy (q := q) (wseries ρ φ.val) (RationalCuspAtlas.matrix i) Y) ≤
        ENNReal.ofReal (‖gradient ρ hρ φ‖ ^ 2) := by
  rw [← energy_lintegral]
  exact CuspHorizontalEnergy.sum_tailEnergy_le ρ hρ (wseries ρ φ.val)
    (contDiffOn_wchart ρ φ.property.1 φ.property.2) (wseries_smul ρ φ.val) hY

end DirichletWeylBound.CuspGradientNorm
