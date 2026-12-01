module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ContinuousVanDerCorput
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.ShortStationaryVanDerCorput

lemma integrable_oscillatory {φ : ℝ → ℝ} {a : ℝ → ℂ} (hφ : Continuous φ)
    (ha : Continuous a) (hi : Integrable a) :
    Integrable (fun v => Complex.exp ((φ v : ℂ)*I)*a v) := by
  apply hi.norm.mono' (by fun_prop : Continuous (fun v => Complex.exp ((φ v : ℂ)*I)*a v)).aestronglyMeasurable
  exact Eventually.of_forall (fun v => by change ‖Complex.exp ((φ v : ℂ)*I)*a v‖≤‖a v‖; rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])

lemma variation_on_interval {a : ℝ → ℂ} (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a))
    {u v : ℝ} (huv : u<v) :
    |∫ w in u..v, ‖derivWithin a (uIcc u v) w‖|≤∫ w : ℝ, ‖deriv a w‖ := by
  have hd (w : ℝ) (hw : w ∈ uIcc u v) : derivWithin a (uIcc u v) w=deriv a w :=
    (ha.differentiable (by norm_num) w).derivWithin (uniqueDiffOn_uIcc huv.ne w hw)
  rw [intervalIntegral.integral_congr (fun w hw => congrArg norm (hd w hw)),
    abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall huv.le (fun w => norm_nonneg _)),
    intervalIntegral.integral_of_le huv.le]
  exact setIntegral_le_integral hi.norm (Eventually.of_forall (fun w => norm_nonneg _))

/-- Finite-interval second-derivative estimate with full-line amplitude variation. -/
lemma interval_bound {φ : ℝ → ℝ} {a : ℝ → ℂ} {L M u v : ℝ}
    (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a))
    (hL : 0<L) (hφ2 : ∀ w, L≤|iteratedDeriv 2 φ w|) (hM : ∀ w, ‖a w‖≤M) (huv : u<v) :
    ‖∫ w in u..v, Complex.exp ((φ w : ℂ)*I)*a w‖≤
      8*L^(-1/2 : ℝ)*(M+∫ w : ℝ, ‖deriv a w‖) := by
  have h := ContinuousVanDerCorput.norm_integral_exp_mul_I_le_of_order_ge_two (k := 2)
    (by norm_num) hφ.contDiffOn ha.contDiffOn
    (fun w hw => by rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc huv.ne) hφ.contDiffAt hw]; exact hφ2 w) hL
  simp only [smul_eq_mul] at h
  have hc : ContinuousVanDerCorput.VanDerCorput.c 2=(8 : ℝ) := by norm_num [ContinuousVanDerCorput.VanDerCorput.c]
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hM v) (variation_on_interval ha hi huv)) (by positivity))

/-- Genuine full-line van der Corput: obtained from finite intervals and integrable tails. -/
theorem full_line_bound {φ : ℝ → ℝ} {a : ℝ → ℂ} {L M : ℝ}
    (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 1 a) (hia : Integrable a) (hid : Integrable (deriv a))
    (hL : 0<L) (hφ2 : ∀ w, L≤|iteratedDeriv 2 φ w|) (hM : ∀ w, ‖a w‖≤M) :
    ‖∫ w : ℝ, Complex.exp ((φ w : ℂ)*I)*a w‖≤
      8*L^(-1/2 : ℝ)*(M+∫ w : ℝ, ‖deriv a w‖) := by
  have hi := integrable_oscillatory hφ.continuous ha.continuous hia
  have ht := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact interval_bound hφ ha hid hL hφ2 hM (by linarith : -r<r)

end DirichletWeylBound.ShortStationaryVanDerCorput
