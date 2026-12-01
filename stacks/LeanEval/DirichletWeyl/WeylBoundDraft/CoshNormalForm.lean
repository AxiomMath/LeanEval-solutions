module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DirichletWeylBound.CoshNormalForm

def coord (v : ℝ) : ℝ := 2 * Real.sinh (v / 2)
def invCoord (u : ℝ) : ℝ := 2 * Real.arsinh (u / 2)
def jacobian (u : ℝ) : ℝ := (Real.sqrt (1 + u ^ 2 / 4))⁻¹

lemma coord_invCoord (u : ℝ) : coord (invCoord u) = u := by
  simp [coord, invCoord]
  ring

lemma invCoord_coord (v : ℝ) : invCoord (coord v) = v := by
  simp [coord, invCoord]
  ring

lemma cosh_invCoord (u : ℝ) : Real.cosh (invCoord u) = 1 + u ^ 2 / 2 := by
  rw [invCoord, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh]
  ring

lemma cosh_normal_form (v : ℝ) : Real.cosh v = 1 + coord v ^ 2 / 2 := by
  simpa only [invCoord_coord] using cosh_invCoord (coord v)

lemma jacobian_pos (u : ℝ) : 0 < jacobian u := by
  unfold jacobian
  positivity

lemma hasDerivAt_invCoord (u : ℝ) : HasDerivAt invCoord (jacobian u) u := by
  have h := ((Real.hasDerivAt_arsinh (u / 2)).comp u
    ((hasDerivAt_id u).div_const 2)).const_mul 2
  refine HasDerivAt.congr_deriv h ?_
  norm_num [jacobian, div_pow]
  ring

lemma contDiff_invCoord : ContDiff ℝ ∞ invCoord := by
  unfold invCoord
  fun_prop

lemma contDiff_jacobian : ContDiff ℝ ∞ jacobian := by
  unfold jacobian
  apply ContDiff.inv
  · apply ContDiff.sqrt
    · fun_prop
    · intro u
      positivity
  · intro u
    positivity

def homeomorph : ℝ ≃ₜ ℝ where
  toFun := coord
  invFun := invCoord
  left_inv := invCoord_coord
  right_inv := coord_invCoord
  continuous_toFun := by unfold coord; fun_prop
  continuous_invFun := contDiff_invCoord.continuous

lemma integral_normal_form (f : ℝ → ℂ) :
    (∫ v : ℝ, f v) = ∫ u : ℝ, (jacobian u : ℂ) * f (invCoord u) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun u _ => (hasDerivAt_invCoord u).hasDerivWithinAt)
    homeomorph.symm.injective.injOn f
  have himg : invCoord '' Set.univ = Set.univ := Set.image_univ.trans
    homeomorph.symm.surjective.range_eq
  change (∫ v in invCoord '' Set.univ, f v) =
    ∫ u in Set.univ, |jacobian u| • f (invCoord u) at h
  simpa only [himg, Measure.restrict_univ, abs_of_pos (jacobian_pos _), Complex.real_smul] using h

def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma cutoff_one {v : ℝ} (hv : |v| ≤ 1) : cutoff v = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using hv

lemma cutoff_even (v : ℝ) : cutoff (-v) = cutoff v := cutoff.neg v

def localized (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  (cutoff (invCoord u) : ℂ) * g (invCoord u) * (jacobian u : ℂ)

lemma localized_compact (g : ℝ → ℂ) : HasCompactSupport (localized g) := by
  have h₀ : HasCompactSupport (fun u : ℝ => cutoff (invCoord u)) :=
    cutoff.hasCompactSupport.comp_homeomorph homeomorph.symm
  have h : HasCompactSupport (fun u : ℝ => (cutoff (invCoord u) : ℂ)) :=
    h₀.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  unfold localized
  exact h.mul_right.mul_right

lemma localized_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (localized g) := by
  unfold localized
  exact ((Complex.ofRealCLM.contDiff.comp (cutoff.contDiff.comp contDiff_invCoord)).mul
    (hg.comp contDiff_invCoord)).mul (Complex.ofRealCLM.contDiff.comp contDiff_jacobian)

def localizedSchwartz (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : SchwartzMap ℝ ℂ :=
  (localized_compact g).toSchwartzMap (localized_smooth hg)

lemma localizedSchwartz_apply (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (u : ℝ) :
    localizedSchwartz g hg u = localized g u := rfl

lemma localized_zero (g : ℝ → ℂ) : localized g 0 = g 0 := by
  simp [localized, invCoord, jacobian, cutoff_one (v := 0) (by norm_num)]

lemma integral_localized_phase (g : ℝ → ℂ) (x : ℝ) :
    (∫ v : ℝ, (cutoff v : ℂ) * g v * Complex.exp (I * x * Real.cosh v)) =
      Complex.exp (I * x) *
        ∫ u : ℝ, localized g u * Complex.exp (I * x * u ^ 2 / 2) := by
  rw [integral_normal_form, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [cosh_invCoord]
  push_cast
  rw [show I * (x : ℂ) * (1 + (u : ℂ) ^ 2 / 2) =
    I * x + I * x * u ^ 2 / 2 by ring, Complex.exp_add]
  unfold localized
  ring

end DirichletWeylBound.CoshNormalForm
