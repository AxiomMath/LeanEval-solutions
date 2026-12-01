module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IntervalPoincare
open MeasureTheory (volume)
open intervalIntegral

/-- The elementary probability-interval square inequality, proved by integrating a square. -/
theorem integral_sq_le (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in (0:ℝ)..1, u x)^2 ≤ ∫ x in (0:ℝ)..1, (u x)^2 := by
  let A : ℝ := ∫ x in (0:ℝ)..1, u x
  have hp : 0 ≤ ∫ x in (0:ℝ)..1, (u x - A)^2 :=
    integral_nonneg_of_forall (by norm_num) (fun x => sq_nonneg _)
  have he : (fun x => (u x-A)^2) = (fun x => (u x)^2 - 2*A*u x + A^2) := by
    funext x
    ring
  have hu2 : IntervalIntegrable (fun x => (u x)^2) volume 0 1 := (hu.pow 2).intervalIntegrable 0 1
  have hul : IntervalIntegrable (fun x => 2*A*u x) volume 0 1 := (hu.const_mul (2*A)).intervalIntegrable 0 1
  rw [he,integral_add (hu2.sub hul) intervalIntegrable_const,integral_sub hu2 hul,
    integral_const_mul,integral_const] at hp
  dsimp [A] at hp
  simp only [sub_zero] at hp
  nlinarith

/-- The actual fundamental theorem gives a uniform anchor bound by derivative L¹ mass. -/
theorem anchor_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖f x - f 0‖ ≤ ∫ t in (0:ℝ)..1, ‖deriv f t‖ := by
  have hi := hf.continuous_deriv_one.norm.intervalIntegrable (μ := volume) (0:ℝ) (1:ℝ)
  have he : (∫ t in (0:ℝ)..x, deriv f t) = f x-f 0 :=
    integral_deriv_eq_sub (fun t _ => (hf.differentiable (by norm_num)).differentiableAt)
      (hf.continuous_deriv_one.intervalIntegrable 0 x)
  rw [← he]
  exact (norm_integral_le_integral_norm hx.1).trans
    (integral_mono_interval le_rfl hx.1 hx.2 (Filter.Eventually.of_forall (fun t => norm_nonneg _)) hi)

/-- Uniform control plus the scalar square inequality gives an L² bound. -/
theorem integral_sq_of_uniform {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {K : ℝ} (_hK : 0 ≤ K)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖f x‖ ≤ K * ∫ t in (0:ℝ)..1, ‖deriv f t‖) :
    (∫ x in (0:ℝ)..1, ‖f x‖^2) ≤ K^2 * ∫ x in (0:ℝ)..1, ‖deriv f x‖^2 := by
  have hL : 0 ≤ ∫ t in (0:ℝ)..1, ‖deriv f t‖ :=
    integral_nonneg_of_forall (by norm_num) (fun t => norm_nonneg _)
  have h := integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1) ((hf.continuous.norm.pow 2).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (K * ∫ t in (0:ℝ)..1, ‖deriv f t‖)^2))
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2)
  simp only [integral_const,sub_zero,one_smul,mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (integral_sq_le _ hf.continuous_deriv_one.norm) (sq_nonneg K))

/-- Zero horizontal mean gives a universal Poincaré constant; periodicity is not needed here. -/
theorem zero_mean {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hm : (∫ x in (0:ℝ)..1, f x) = 0) :
    (∫ x in (0:ℝ)..1, ‖f x‖^2) ≤ 4 * ∫ x in (0:ℝ)..1, ‖deriv f x‖^2 := by
  have h0 : ‖f 0‖ ≤ ∫ t in (0:ℝ)..1, ‖deriv f t‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ))
      (f := fun x => f x-f 0) (fun x hx => anchor_bound hf (by simpa using (Set.Ioc_subset_Icc_self hx)))
    rw [integral_sub (hf.continuous.intervalIntegrable 0 1) intervalIntegrable_const,hm,integral_const] at h
    simpa using h
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖f x‖ ≤ 2 * ∫ t in (0:ℝ)..1, ‖deriv f t‖ := by
    have := norm_add_le (f x-f 0) (f 0)
    simp only [sub_add_cancel] at this
    linarith [anchor_bound hf hx]
  convert integral_sq_of_uniform hf (by norm_num : (0:ℝ) ≤ 2) hb using 1; norm_num

/-- A concrete finite quasiperiodic Poincaré constant, retaining its distance from the trivial mode. -/
@[expose] def twistConstant (lam : ℂ) : ℝ := (1 + ‖lam-1‖⁻¹)^2

theorem twistConstant_nonneg (lam : ℂ) : 0 ≤ twistConstant lam := sq_nonneg _

/-- The endpoint multiplier eliminates the constant mode when lambda is not one. -/
theorem quasiperiodic {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {lam : ℂ} (hlam : lam ≠ 1)
    (hb : f 1 = lam*f 0) :
    (∫ x in (0:ℝ)..1, ‖f x‖^2) ≤ twistConstant lam * ∫ x in (0:ℝ)..1, ‖deriv f x‖^2 := by
  have hd : 0 < ‖lam-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hlam)
  have h0 : ‖f 0‖ ≤ ‖lam-1‖⁻¹ * ∫ t in (0:ℝ)..1, ‖deriv f t‖ := by
    have h := anchor_bound hf (x := 1) ⟨by norm_num,le_rfl⟩
    rw [hb,show lam*f 0-f 0 = (lam-1)*f 0 by ring,norm_mul] at h
    exact (le_inv_mul_iff₀ hd).mpr h
  apply integral_sq_of_uniform hf (by positivity : (0:ℝ) ≤ 1+‖lam-1‖⁻¹)
  intro x hx
  have ht := norm_add_le (f x-f 0) (f 0)
  simp only [sub_add_cancel] at ht
  nlinarith [anchor_bound hf hx]

end DirichletWeylBound.IntervalPoincare
