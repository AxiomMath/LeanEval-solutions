module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.TripleStationaryTaylor

def polynomial (N : ℕ) (r : ℝ) : ℂ := ∑ j ∈ Finset.range N, (I*(r : ℂ))^j/(j.factorial : ℂ)
def curve (r t : ℝ) : ℂ := Complex.exp (I*(r : ℂ)*(t : ℂ))

lemma contDiff_curve (r : ℝ) : ContDiff ℝ ∞ (curve r) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma iteratedDeriv_curve (r : ℝ) (j : ℕ) :
    iteratedDeriv j (curve r)=fun t => (I*(r : ℂ))^j*curve r t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have h := (((hasDerivAt_id t).ofReal_comp.const_mul (I*(r : ℂ))).cexp).const_mul ((I*(r : ℂ))^j)
    convert h.deriv using 1
    · rfl
    · dsimp [curve]
      rw [pow_succ]
      ring

lemma norm_iteratedDeriv_curve (r : ℝ) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (curve r) t‖=|r|^j := by
  rw [iteratedDeriv_curve,norm_mul,norm_pow,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have he : curve r t=Complex.exp (I*((r*t : ℝ) : ℂ)) := by unfold curve;congr 1;push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal,mul_one]

lemma taylor_eq (n : ℕ) (r : ℝ) : taylorWithinEval (curve r) n (Icc 0 1) 0 1=polynomial (n+1) r := by
  rw [taylor_within_apply]
  unfold polynomial
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1))
    ((contDiff_curve r).of_le (by simp)).contDiffAt (by norm_num),iteratedDeriv_curve]
  simp [curve,div_eq_mul_inv,mul_comm]

/-- Genuine finite Taylor remainder on the imaginary axis, without an exponential loss. -/
theorem norm_remainder (N : ℕ) (r : ℝ) :
    ‖Complex.exp (I*(r : ℂ))-polynomial N r‖≤|r|^N := by
  cases N with
  | zero => simp [polynomial,Complex.norm_exp_I_mul_ofReal]
  | succ n =>
    have hb : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (n+1) (curve r) (Icc 0 1) t‖≤|r|^(n+1) := by
      intro t ht
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1))
        ((contDiff_curve r).of_le (by simp)).contDiffAt ht,norm_iteratedDeriv_curve]
    have h := taylor_mean_remainder_bound (by norm_num : (0 : ℝ)≤1)
      ((contDiff_curve r).of_le (by simp)).contDiffOn (by norm_num : (1 : ℝ) ∈ Icc 0 1) hb
    rw [taylor_eq] at h
    simp only [curve,Complex.ofReal_one,mul_one,sub_zero,one_pow,mul_one] at h
    exact h.trans (div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)))

end DirichletWeylBound.TripleStationaryTaylor
