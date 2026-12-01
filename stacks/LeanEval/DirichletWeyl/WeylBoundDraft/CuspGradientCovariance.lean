module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspGradientCovariance
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientEnergy CompactQuotientEnergyCoordinates HyperbolicQuotient
open CuspScaling MeasureTheory CongruenceSubgroup CompactPoincareSeries
open scoped ContDiff
variable {q : ℕ}

/-- Multiplication by a scalar scales the actual full gradient by its squared norm. -/
theorem energyDensity_const_mul (F : ℍ → ℂ) (c : ℂ) (z : ℍ)
    (hF : DifferentiableAt ℝ (coord F) z) :
    energyDensity (fun w => c * F w) z = ‖c‖ ^ 2 * energyDensity F z := by
  have he : coord (fun w => c * F w) = fun w => c * coord F w := rfl
  simp only [energyDensity, he, D, fderiv_const_mul hF,
    smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- Every width normalization preserves the genuine hyperbolic energy density. -/
theorem scaling_energy [NeZero q] (F : ℍ → ℂ) (σ : KloostermanCosets.SL2) (z : ℍ)
    (hF : DifferentiableAt ℝ (coord F) (scaling q σ • z : ℍ)) :
    energyDensity (fun w => F (scaling q σ • w)) z =
      energyDensity F (scaling q σ • z) := by
  apply MobiusGradient.energyDensity_smul F _ _ z hF
  change 0 < ((scaling q σ).det : ℝ)
  rw [scaling_det]
  norm_num

/-- Smooth unitary automorphy makes the actual energy invariant on the effective quotient. -/
theorem energy_invariant (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (F : ℍ → ℂ) (hF : ContDiffOn ℝ 1 (coord F) upper)
    (ha : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    (g : effectiveGamma0 q) (z : ℍ) :
    energyDensity F (g • z) = energyDensity F z := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective q g
  have hd (w : ℍ) : DifferentiableAt ℝ (coord F) w :=
    (hF.contDiffAt (upper_open.mem_nhds w.im_pos)).differentiableAt (by norm_num)
  have hp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ a.val).val.det := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ a.val).det : ℝ)
    simp
  have he := MobiusGradient.energyDensity_smul F _ hp z (hd _)
  have hfun : (fun w : ℍ => F (Matrix.SpecialLinearGroup.mapGL ℝ a.val • w)) =
      fun w => ρ (gamma0Projection q a) * F w := by
    funext w
    exact ha (gamma0Projection q a) w
  rw [hfun, energyDensity_const_mul F _ z (hd z), hρ, one_pow, one_mul] at he
  exact he.symm

/-- Smooth coordinate functions give a genuinely measurable energy density. -/
theorem measurable_energy (F : ℍ → ℂ) (hF : ContDiffOn ℝ ∞ (coord F) upper) :
    Measurable (energyDensity F) := by
  have hd (v : ℂ) : Continuous (fun z : ℍ => D (coord F) v z) :=
    ((smoothOn_D hF v).continuousOn.comp_continuous continuous_coe (fun z => z.im_pos))
  exact ((UpperHalfPlane.continuous_im.pow 2).mul (((hd 1).norm.pow 2).add ((hd Complex.I).norm.pow 2))).measurable

end DirichletWeylBound.CuspGradientCovariance
