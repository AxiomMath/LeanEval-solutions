module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticEisensteinResidueTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.Gamma0CovolumeIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularDomainArea
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticResidueVolume
open Complex MeasureTheory HyperbolicQuotient QuadraticConstantVector
open EisensteinContinuation EisensteinScattering EisensteinRegularizedContinuation
open QuadraticEisensteinResidueTrace Gamma0CovolumeIndex

lemma level_one_residue : scatteringFactor (1 : DirichletCharacter ℂ 1) 1/2=3/(Real.pi:ℂ) := by
  have hp : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt Real.pi:ℂ)^2=(Real.pi:ℂ) := by
    rw [←ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
  norm_num [scatteringFactor,squareIndicator,Gamma_one_half_eq,riemannZeta_two]
  field_simp
  rw [show (Real.pi:ℂ)^(1/2:ℂ)=(Real.sqrt Real.pi:ℂ) by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]; norm_num]
  linear_combination 6*hs

/-- Exact original quotient volume with the true subgroup index; all moduli including one and even levels. -/
theorem covolume_index (q : ℕ) [NeZero q] :
    QuadraticConstantVector.covolume q=((CongruenceSubgroup.Gamma0 q).index:ℝ)*(Real.pi/3) := by
  rw [covolume_eq,ModularDomainArea.volume_fdo]

/-- The actual infinity Eisenstein residue equals the inverse actual quotient covolume. -/
theorem residue_eq (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    scatteringFactor χ 1/2=(QuadraticConstantVector.covolume q:ℂ)⁻¹ := by
  have h := residue_index χ hχ
  rw [level_one_residue] at h
  have hv : (QuadraticConstantVector.covolume q:ℂ)≠0 := ofReal_ne_zero.mpr (covolume_pos q).ne'
  apply (mul_eq_one_iff_eq_inv₀ hv).mp
  rw [covolume_index]
  push_cast
  calc
    _ = (((CongruenceSubgroup.Gamma0 q).index:ℂ)*(scatteringFactor χ 1/2))*((Real.pi:ℂ)/3) := by ring
    _ = 1 := by rw [h]; field_simp

/-- Literal original pole-removed continuation has exactly the constant projection normalization. -/
theorem regularized_one (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (p : ℝ×ℝ) : regularizedE χ 1 p=(QuadraticConstantVector.covolume q:ℂ)⁻¹ := by
  rw [regularizedE_one,residue_eq q χ hχ]

end DirichletWeylBound.QuadraticResidueVolume
