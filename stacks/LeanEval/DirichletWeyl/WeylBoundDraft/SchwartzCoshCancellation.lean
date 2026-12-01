module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshCancellationBound
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzCoshCancellation
open Complex MeasureTheory
open scoped SchwartzMap

/-- The positive hyperbolic Laplace cutoff of an actual Schwartz amplitude. -/
@[expose] def laplace (c : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∫ u : ℝ, (Real.exp (-x*Real.cosh (c*u)) : ℂ)*g u

lemma integrable_moment (N : ℕ) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun u : ℝ => (1+|u|)^N*‖g u‖) := by
  have hi := (g.integrable.norm.add (g.integrable_pow_mul volume N)).const_mul ((2:ℝ)^N)
  apply hi.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro u
  change ‖(1+|u|)^N*‖g u‖‖ ≤ 2^N*(‖g u‖+‖u‖^N*‖g u‖)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc
    _ ≤ (2^N*(1+|u|^N))*‖g u‖ :=
      mul_le_mul_of_nonneg_right (CenteredExponentialMoments.one_add_pow_le N (abs_nonneg u)) (norm_nonneg _)
    _ = _ := by ring

@[expose] def moment (N : ℕ) (g : 𝓢(ℝ, ℂ)) : ℝ := ∫ u : ℝ, (1+|u|)^N*‖g u‖

lemma moment_nonneg (N : ℕ) (g : 𝓢(ℝ, ℂ)) : 0 ≤ moment N g := by
  unfold moment
  exact integral_nonneg (fun _ => by positivity)

lemma cutoff_norm_le_one (c : ℝ) {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    ‖(Real.exp (-x*Real.cosh (c*u)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (Real.cosh_pos _).le

lemma integrable_cutoff (c : ℝ) (g : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun u : ℝ => (Real.exp (-x*Real.cosh (c*u)) : ℂ)*g u) := by
  apply g.integrable.norm.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro u
  change ‖(Real.exp (-x*Real.cosh (c*u)) : ℂ)*g u‖ ≤ ‖g u‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_le_one c hx u)

/-- The cancellation here is an actual absolutely convergent integral identity. -/
lemma laplace_sub_one (c : ℝ) (g : 𝓢(ℝ, ℂ)) (hg : (∫ u : ℝ, g u)=0)
    {x : ℝ} (hx : 0 ≤ x) :
    laplace c g x = ∫ u : ℝ, ((Real.exp (-x*Real.cosh (c*u)) : ℂ)-1)*g u := by
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrable_cutoff c g hx) g.integrable, hg, sub_zero]
  rfl

/-- Arbitrary inverse-logarithmic decay follows from a zero Schwartz integral. -/
theorem small_x (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (g : 𝓢(ℝ, ℂ))
    (hg : (∫ u : ℝ, g u)=0) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    ‖laplace c g x‖ ≤ CoshCancellationBound.constant N c * moment N g / (1+|Real.log x|)^N := by
  rw [laplace_sub_one c g hg hx.le]
  let B : ℝ := CoshCancellationBound.constant N c / (1+|Real.log x|)^N
  have hi : Integrable (fun u : ℝ => B*((1+|u|)^N*‖g u‖)) :=
    (integrable_moment N g).const_mul B
  have hb : ∀ u : ℝ, ‖((Real.exp (-x*Real.cosh (c*u)) : ℂ)-1)*g u‖ ≤ B*((1+|u|)^N*‖g u‖) := by
    intro u
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (CoshCancellationBound.constant N c*(1+|u|)^N/(1+|Real.log x|)^N)*‖g u‖ :=
        mul_le_mul_of_nonneg_right (CoshCancellationBound.small_x N hc hx hx1 u) (norm_nonneg _)
      _ = _ := by dsimp [B]; ring
  have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)
  rw [integral_const_mul] at h
  convert h using 1
  dsimp [B, moment]
  ring

/-- Exponential decay on the entire positive axis, with the exact Schwartz L¹ constant. -/
theorem exp_bound (c : ℝ) (g : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 ≤ x) :
    ‖laplace c g x‖ ≤ (∫ u : ℝ, ‖g u‖) * Real.exp (-x) := by
  have hi := (g.integrable (μ := volume)).norm.const_mul (Real.exp (-x))
  have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall (fun u : ℝ => show
      ‖(Real.exp (-x*Real.cosh (c*u)) : ℂ)*g u‖ ≤ Real.exp (-x)*‖g u‖ from by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [Real.one_le_cosh (c*u)]))
  rw [integral_const_mul] at h
  simpa only [laplace, mul_comm] using h

end DirichletWeylBound.SchwartzCoshCancellation
