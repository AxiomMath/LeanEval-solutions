module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.VolumePreservingFourierChange
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSchwartz
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryGaussianFourier
open Complex UpperHalfPlane BinaryGaussianCoordinates
open scoped SchwartzMap FourierTransform

/-- The genuine positive radial Gaussian as a Schwartz function on real Euclidean two-space. -/
def radial (t : ℝ) (ht : 0<t) : 𝓢(Space,ℂ) :=
  (TernaryThetaSchwartz.of_temperate_exponent (fun v : Space=>-(Real.pi*t)*‖v‖^2)
    ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq Space))
    (mul_pos Real.pi_pos ht) (fun _=>le_rfl)).postcompCLM Complex.ofRealCLM

lemma radial_apply (t : ℝ) (ht : 0<t) (v : Space) :
    radial t ht v=Complex.exp (-((Real.pi*t:ℝ):ℂ)*(‖v‖:ℂ)^2) := by
  rw [radial,SchwartzMap.postcompCLM_apply]
  change ((Real.exp (-(Real.pi*t)*‖v‖^2):ℝ):ℂ)=_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rfl

/-- The actual binary Gaussian of the upper half-plane cusp form. -/
def gaussian (z : ℍ) (t : ℝ) (ht : 0<t) : 𝓢(Space,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordinates z) (radial t ht)

lemma gaussian_apply (z : ℍ) (t : ℝ) (ht : 0<t) (v : Space) :
    gaussian z t ht v=Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z v:ℂ)) := by
  change radial t ht (coordinates z v)=_
  rw [radial_apply,←Complex.ofReal_pow,norm_coordinates]

lemma radial_fourier (t : ℝ) (ht : 0<t) (w : Space) :
    𝓕 (radial t ht : Space→ℂ) w=(t:ℂ)⁻¹*
      Complex.exp (-((Real.pi/t:ℝ):ℂ)*(‖w‖:ℂ)^2) := by
  have hb : 0<(((Real.pi*t:ℝ):ℂ)).re := by simpa using mul_pos Real.pi_pos ht
  have h := fourier_gaussian_innerProductSpace hb w
  have he : (radial t ht : Space→ℂ)=(fun v : Space=>Complex.exp (-((Real.pi*t:ℝ):ℂ)*(‖v‖:ℂ)^2)) :=
    funext (radial_apply t ht)
  rw [he,h]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hn : (Module.finrank ℝ Space/2:ℂ)=1 := by simp [Space]
  rw [hn,Complex.cpow_one]
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

/-- Rotation of the actual integer frequency pair, with the determinant-one sign convention. -/
def rotate (w : Space) : Space := WithLp.toLp 2 ![w 1,-w 0]

/-- Exact binary Gaussian Fourier formula; the Jacobian and dimension give precisely t^-1. -/
lemma gaussian_fourier (z : ℍ) (t : ℝ) (ht : 0<t) (w : Space) :
    𝓕 (gaussian z t ht : Space→ℂ) w=(t:ℂ)⁻¹*
      Complex.exp (-((Real.pi/t:ℝ):ℂ)*(quadratic z (rotate w):ℂ)) := by
  have he : (gaussian z t ht : Space→ℂ)=(fun v=>radial t ht (coordinates z v)) := rfl
  rw [he,VolumePreservingFourierChange.fourier_comp (coordinates z) (coordinates_preserving z)
    (dual z) (inner_dual z),radial_fourier,←Complex.ofReal_pow,norm_dual]
  rfl

end DirichletWeylBound.BinaryGaussianFourier
