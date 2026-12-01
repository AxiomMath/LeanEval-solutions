module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketTanhJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortTestBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralCauchy

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GrowingPacketElementaryJets

open Complex Set Filter Metric Finset
open scoped Topology ContDiff

lemma analyticAt_sech {z : ℂ} (hz : |z.im| ≤ 1) :
    AnalyticAt ℂ (fun w : ℂ => 1/Complex.cosh w) z :=
  analyticAt_const.div (by fun_prop) (SpectralTest.cosh_ne_zero hz)

lemma contDiff_sech : ContDiff ℝ ∞ (fun u : ℝ => 1/(Real.cosh u : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hh : ContDiffAt ℝ ∞ (fun w : ℂ => 1/Complex.cosh w) (u : ℂ) :=
    (show ContDiffAt ℂ ∞ (fun w : ℂ => 1/Complex.cosh w) (u : ℂ) from
      (analyticAt_sech (by simp)).contDiffAt).restrict_scalars ℝ
  simpa only [Complex.ofReal_cosh, Function.comp_def] using hh.comp u Complex.ofRealCLM.contDiff.contDiffAt

lemma exists_sech_jet_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
    ‖iteratedDeriv n (fun x : ℝ => 1/(Real.cosh x : ℂ)) u‖ ≤ C*Real.exp (-|u|) := by
  have hcos := ShortTestBounds.cos_one_pos
  refine ⟨(n.factorial : ℝ)*(2/Real.cos 1)*Real.exp 1*2^n,by positivity,?_⟩
  intro u
  have hh (z : ℂ) (hz : z ∈ closedBall (u : ℂ) (1/2)) :
      |z.im| ≤ 1 ∧ |z.re-u| ≤ 1 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hi := (Complex.abs_im_le_norm (z-(u : ℂ))).trans hz
    have hr := (Complex.abs_re_le_norm (z-(u : ℂ))).trans hz
    simp only [sub_im,ofReal_im,sub_zero,sub_re,ofReal_re] at hi hr
    constructor <;> linarith
  have hd : DiffContOnCl ℂ (fun w : ℂ => 1/Complex.cosh w) (ball (u : ℂ) (1/2)) := by
    refine ⟨fun z hz => (analyticAt_sech (hh z (ball_subset_closedBall hz)).1).differentiableAt.differentiableWithinAt,?_⟩
    rw [closure_ball _ (by norm_num : (1/2 : ℝ) ≠ 0)]
    exact fun z hz => (analyticAt_sech (hh z hz).1).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere (u : ℂ) (1/2), ‖1/Complex.cosh z‖ ≤
      (2/Real.cos 1)*Real.exp 1*Real.exp (-|u|) := by
    intro z hz
    obtain ⟨hi,hr⟩ := hh z (sphere_subset_closedBall hz)
    have htri := abs_add_le (u-z.re) z.re
    rw [sub_add_cancel,abs_sub_comm] at htri
    calc
      _ ≤ (2/Real.cos 1)*Real.exp (-|z.re|) := ShortTestBounds.norm_one_div_cosh_le hi
      _ ≤ (2/Real.cos 1)*Real.exp (1-|u|) := by gcongr; linarith
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
  have he : (fun x : ℝ => 1/(Real.cosh x : ℂ)) = fun x : ℝ => 1/Complex.cosh (x : ℂ) := by
    funext x
    rw [Complex.ofReal_cosh]
  rw [he,SpectralCauchy.iteratedDeriv_real_eq (fun t => analyticAt_sech (by simp))]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hd hb).trans_eq
  rw [div_pow,one_pow]
  simp only [div_eq_mul_inv,one_mul,inv_inv]
  ring

lemma exists_monomial_jet_bound (n j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
    ‖iteratedDeriv n (fun x : ℝ => (x : ℂ)^j) u‖ ≤ C*(1+|u|)^j := by
  refine ⟨(j.descFactorial n : ℝ)+1,by positivity,?_⟩
  intro u
  rw [SpectralCauchy.iteratedDeriv_real_eq (f := fun z : ℂ => z^j) (fun t => by fun_prop),iteratedDeriv_pow]
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  have hp : |u|^(j-n) ≤ (1+|u|)^j := by
    calc
      _ ≤ (1+|u|)^(j-n) := by gcongr; linarith [abs_nonneg u]
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg u]) (Nat.sub_le j n)
  calc
    _ ≤ (j.descFactorial n : ℝ)*(1+|u|)^j := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by gcongr; linarith

/-- Finite higher Leibniz calculus used by the actual rescaled packet density. -/
lemma norm_iteratedDeriv_mul_le {f g : ℝ → ℂ} {u A B : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfa : ∀ r : ℕ, r ≤ n → ‖iteratedDeriv r f u‖ ≤ A)
    (hgb : ∀ r : ℕ, r ≤ n → ‖iteratedDeriv r g u‖ ≤ B) :
    ‖iteratedDeriv n (fun x => f x*g x) u‖ ≤ (∑ r ∈ range (n+1), (n.choose r : ℝ))*A*B := by
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ r ∈ range (n+1), ‖(n.choose r : ℂ)*iteratedDeriv r f u*iteratedDeriv (n-r) g u‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range (n+1), (n.choose r : ℝ)*A*B := by
      apply sum_le_sum
      intro r hr
      simp only [norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfa r (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hr))
        (by positivity)) (hgb (n-r) (Nat.sub_le n r)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_mul,sum_mul]

end DirichletWeylBound.GrowingPacketElementaryJets
