module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogExponentialMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicSeedDiagonal
public import Mathlib.Analysis.Real.Pi.Bounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzSeed

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogProfileQuantitative
open MeasureTheory Set

lemma large_decay (r : ℝ) : Real.exp (-(2*Real.pi*Real.exp r))≤Real.exp (-r) := by
  apply Real.exp_le_exp.mpr
  have h := Real.add_one_le_exp r
  have hp : 1≤2*Real.pi := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hp (Real.exp_pos r).le]

variable {F : ℝ→ℂ} {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
  (hs : ∀r,‖F r‖≤A*Real.exp ((5/4)*r))
  (hl : ∀r,‖F r‖≤B*Real.exp (-(2*Real.pi*Real.exp r)))

include hA hB hs hl
lemma decay_bound (r : ℝ) : ‖F r‖≤(A+B)*Real.exp (-|r|) := by
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    exact (hl r).trans ((mul_le_mul_of_nonneg_left (large_decay r) hB).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.exp_pos _).le))
  · rw [abs_of_neg (lt_of_not_ge hr),neg_neg]
    exact (hs r).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show (5/4)*r≤r by linarith)) hA).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_pos _).le))

omit hA hs in
lemma bounded (r : ℝ) : ‖F r‖≤B :=
  (hl r).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

lemma moment_pointwise (r : ℝ) : Real.exp (-r)*‖F r‖≤(A+B)*Real.exp (-(1/4)*|r|) := by
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    calc
      _ ≤ B*Real.exp (-r) := by nlinarith [mul_le_mul_of_nonneg_left (bounded hB hl r) (Real.exp_pos (-r)).le]
      _ ≤ (A+B)*Real.exp (-(1/4)*r) := by
        have he := Real.exp_le_exp.mpr (show -r≤-(1/4)*r by linarith)
        nlinarith [mul_le_mul_of_nonneg_left he hB,mul_nonneg hA (Real.exp_pos (-(1/4)*r)).le]
  · rw [abs_of_neg (lt_of_not_ge hr)]
    calc
      _ ≤ Real.exp (-r)*(A*Real.exp ((5/4)*r)) := mul_le_mul_of_nonneg_left (hs r) (Real.exp_pos _).le
      _ = A*Real.exp (-(1/4)*(-r)) := by rw [mul_left_comm,←Real.exp_add];congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_pos _).le

lemma moment_bound (hi : Integrable (fun r => Real.exp (-r)*‖F r‖)) :
    (∫r,Real.exp (-r)*‖F r‖)≤(A+B)*(∫r : ℝ,Real.exp (-(1/4)*|r|)) := by
  simpa only [integral_const_mul] using integral_mono hi
    ((ExponentialFourierMoment.integrable_exp_abs (by norm_num : (0:ℝ)<1/4)).const_mul (A+B))
    (moment_pointwise hA hB hs hl)

lemma energy_bound (hi : Integrable (fun r => ‖F r‖^2)) :
    (∫r,‖F r‖^2)≤(A+B)^2*(∫r : ℝ,Real.exp (-2*|r|)) := by
  apply (integral_mono hi
    ((ExponentialFourierMoment.integrable_exp_abs (by norm_num : (0:ℝ)<2)).const_mul ((A+B)^2)) ?_).trans_eq
    (integral_const_mul _ _)
  intro r
  calc
    _ ≤ ((A+B)*Real.exp (-|r|))^2 := pow_le_pow_left₀ (norm_nonneg _) (decay_bound hA hB hs hl r) 2
    _ = _ := by rw [mul_pow,←Real.exp_nat_mul];congr 2;ring

omit hA hB hs hl in
lemma mass_eq_log (F : ℝ→ℂ) : HyperbolicSeedDiagonal.mass (LogSchwartzSeed.seed F)=∫r : ℝ,‖F r‖^2 := by
  unfold HyperbolicSeedDiagonal.mass
  rw [←integral_comp_exp]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [smul_eq_mul,LogSchwartzSeed.seed,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Real.exp_pos r).le,Real.log_exp]
  field_simp

end DirichletWeylBound.LogProfileQuantitative
