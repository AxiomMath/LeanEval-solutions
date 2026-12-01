module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GrowingPacketTanhJets
open Complex Set Filter Metric
open scoped Topology

lemma cosh_ne_zero_and_norm_tanh_le_of_re {z : ℂ} (hz : 1 ≤ z.re) :
    Complex.cosh z ≠ 0 ∧ ‖Complex.tanh z‖ ≤ 4 := by
  have hE : 2 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
  have hsmall : Real.exp (-z.re) ≤ Real.exp z.re/2 := by
    rw [Real.exp_neg]
    calc
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hE
      _ ≤ _ := by linarith
  have hlow : Real.exp z.re/2 ≤ ‖Complex.exp z + Complex.exp (-z)‖ := by
    have h := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
    simp only [norm_exp,norm_neg,neg_re,sub_neg_eq_add] at h
    linarith
  have hpos : 0 < ‖Complex.exp z + Complex.exp (-z)‖ := lt_of_lt_of_le (by positivity) hlow
  have hn : Complex.cosh z ≠ 0 := by
    rw [Complex.cosh]
    exact div_ne_zero (norm_pos_iff.mp hpos) (by norm_num)
  refine ⟨hn,?_⟩
  have hu : ‖Complex.exp z - Complex.exp (-z)‖ ≤ 2*Real.exp z.re := by
    have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
    simp only [norm_exp,neg_re] at h
    linarith
  rw [Complex.tanh_eq_sinh_div_cosh,Complex.sinh,Complex.cosh,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0),norm_div]
  apply (div_le_div₀ (by positivity) hu (by positivity : 0 < Real.exp z.re/2) hlow).trans
  exact le_of_eq (by field_simp; norm_num)

lemma cosh_ne_zero_and_norm_tanh_le {z : ℂ} (hz : 1 ≤ |z.re|) :
    Complex.cosh z ≠ 0 ∧ ‖Complex.tanh z‖ ≤ 4 := by
  rcases le_abs.mp hz with hp | hn
  · exact cosh_ne_zero_and_norm_tanh_le_of_re hp
  · have h := cosh_ne_zero_and_norm_tanh_le_of_re (z := -z) (by simpa using hn)
    simpa only [Complex.cosh_neg,Complex.tanh_neg,norm_neg] using h

lemma analyticAt_tanh {z : ℂ} (hz : Complex.cosh z ≠ 0) : AnalyticAt ℂ Complex.tanh z := by
  change AnalyticAt ℂ (fun w => Complex.sinh w / Complex.cosh w) z
  exact (by fun_prop : AnalyticAt ℂ Complex.sinh z).div (by fun_prop) hz

lemma real_part_on_height_ball {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ}
    (hz : z ∈ closedBall (t : ℂ) (|t|/2)) : 1 ≤ |z.re| := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hh := (Complex.abs_re_le_norm (z-(t : ℂ))).trans hz
  simp only [sub_re,ofReal_re] at hh
  have h := abs_add_le (t-z.re) z.re
  rw [sub_add_cancel,abs_sub_comm] at h
  linarith

/-- Cauchy on a disk proportional to the real height gives the scalar tanh symbol bounds. -/
lemma norm_iteratedDeriv_complex_tanh (n : ℕ) {t : ℝ} (ht : 2 ≤ |t|) :
    ‖iteratedDeriv n Complex.tanh (t : ℂ)‖ ≤ (n.factorial : ℝ)*4*2^n/|t|^n := by
  have hr : 0 < |t|/2 := by linarith
  have ha (z : ℂ) (hz : z ∈ closedBall (t : ℂ) (|t|/2)) : AnalyticAt ℂ Complex.tanh z :=
    analyticAt_tanh (cosh_ne_zero_and_norm_tanh_le (real_part_on_height_ball ht hz)).1
  have hd : DiffContOnCl ℂ Complex.tanh (ball (t : ℂ) (|t|/2)) := by
    refine ⟨fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,?_⟩
    rw [closure_ball _ hr.ne']
    exact fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere (t : ℂ) (|t|/2), ‖Complex.tanh z‖ ≤ 4 :=
    fun z hz => (cosh_ne_zero_and_norm_tanh_le (real_part_on_height_ball ht (sphere_subset_closedBall hz))).2
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd hb).trans_eq
  rw [div_pow]
  field_simp

lemma iteratedDeriv_tanh_restrict_real (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => Complex.tanh (u : ℂ)) =
      fun u : ℝ => iteratedDeriv n Complex.tanh (u : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext u
    have hn : Complex.cosh (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact_mod_cast (Real.cosh_pos u).ne'
    have hd : DifferentiableAt ℂ (iteratedDeriv n Complex.tanh) (u : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((analyticAt_tanh hn).iterated_deriv n).differentiableAt
    simpa only [iteratedDeriv_succ] using hd.hasDerivAt.comp_ofReal.deriv

lemma norm_iteratedDeriv_tanh (n : ℕ) {t : ℝ} (ht : 2 ≤ |t|) :
    ‖iteratedDeriv n (fun u : ℝ => Complex.tanh (u : ℂ)) t‖ ≤
      (n.factorial : ℝ)*4*2^n/|t|^n := by
  rw [iteratedDeriv_tanh_restrict_real]
  exact norm_iteratedDeriv_complex_tanh n ht

lemma contDiff_tanh (n : ℕ) : ContDiff ℝ n (fun u : ℝ => Complex.tanh (u : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hn : Complex.cosh (u : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos u).ne'
  have hh : ContDiffAt ℝ n Complex.tanh (u : ℂ) :=
    (show ContDiffAt ℂ n Complex.tanh (u : ℂ) from (analyticAt_tanh hn).contDiffAt).restrict_scalars ℝ
  exact hh.comp u Complex.ofRealCLM.contDiff.contDiffAt

lemma norm_iteratedDeriv_tanh_pi (n : ℕ) {t : ℝ} (ht : 2 ≤ |t|) :
    ‖iteratedDeriv n (fun u : ℝ => (Real.tanh (Real.pi*u) : ℂ)) t‖ ≤
      (n.factorial : ℝ)*4*2^n/|t|^n := by
  have he : (fun u : ℝ => (Real.tanh (Real.pi*u) : ℂ)) =
      fun u : ℝ => Complex.tanh ((Real.pi*u : ℝ) : ℂ) := by funext u; exact Complex.ofReal_tanh _
  rw [he,iteratedDeriv_comp_const_smul (contDiff_tanh n) Real.pi,norm_smul,
    Real.norm_eq_abs,abs_pow,abs_of_pos Real.pi_pos]
  have ht' : 2 ≤ |Real.pi*t| := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.two_le_pi]
  calc
    _ ≤ Real.pi^n*((n.factorial : ℝ)*4*2^n/|Real.pi*t|^n) :=
      mul_le_mul_of_nonneg_left (norm_iteratedDeriv_tanh n ht') (by positivity)
    _ = _ := by rw [abs_mul,abs_of_pos Real.pi_pos,mul_pow]; field_simp

end DirichletWeylBound.GrowingPacketTanhJets
