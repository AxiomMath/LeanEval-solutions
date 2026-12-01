module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LinearVolterraSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LinearVolterraSolution
open MeasureTheory Set Filter LinearVolterraSeries
open scoped Topology Nat ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma summable {A : ℝ→E→L[ℝ]E} (hA : Continuous A) {K : ℝ} (hK : 0≤K)
    (hb : ∀s,‖A s‖≤K) (x : E) (t : ℝ) : Summable (fun n=>term A x n t) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K*|t|)).mul_right ‖x‖)
    (fun n=>norm_term hA hK hb x n t)

/-- The actual convergent Volterra series at every real time. -/
def solution (A : ℝ→E→L[ℝ]E) (x : E) (t : ℝ) : E := ∑'n,term A x n t

omit [CompleteSpace E] in
lemma initial (A : ℝ→E→L[ℝ]E) (x : E) : solution A x 0=x := by
  rw [solution,tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [term]

lemma hasDerivAt {A : ℝ→E→L[ℝ]E} (hA : Continuous A) {K : ℝ} (hK : 0≤K)
    (hb : ∀s,‖A s‖≤K) (x : E) (t : ℝ) :
    HasDerivAt (solution A x) (A t (solution A x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0<R := by dsimp [R];positivity
  have ht : t∈Ioo (-R) R := by
    constructor <;> dsimp [R] <;> linarith [le_abs_self t,neg_abs_le t]
  have hzero : (0:ℝ)∈Ioo (-R) R := ⟨by linarith, hR⟩
  have hsum : Summable (fun n : ℕ=>K*((K*R)^n/(n.factorial:ℝ)*‖x‖)) :=
    ((Real.summable_pow_div_factorial (K*R)).mul_right ‖x‖).mul_left K
  have H := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n y _=>hasDerivAt_term_succ hA x n y) (fun n y hy=>?_) hzero
    (show Summable (fun n=>term A x (n+1) 0) by simp [term]) ht
  · rw [←(A t).map_tsum (summable hA hK hb x t)] at H
    convert H.const_add x using 1
    · funext s
      exact (summable hA hK hb x s).tsum_eq_zero_add
    · rfl
  · calc
      ‖A y (term A x n y)‖≤K*‖term A x n y‖ :=
        (A y).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _))
      _≤K*((K*|y|)^n/(n.factorial:ℝ)*‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_term hA hK hb x n y) hK
      _≤K*((K*R)^n/(n.factorial:ℝ)*‖x‖) := by
        gcongr
        exact (abs_lt.mpr hy).le

lemma smooth {A : ℝ→E→L[ℝ]E} (hA : ContDiff ℝ ∞ A) {K : ℝ} (hK : 0≤K)
    (hb : ∀s,‖A s‖≤K) (x : E) : ContDiff ℝ ∞ (solution A x) := by
  have hd := hasDerivAt hA.continuous hK hb x
  have hdiff : Differentiable ℝ (solution A x) := fun t=>(hd t).differentiableAt
  have heq : deriv (solution A x)=(fun t=>A t (solution A x t)) := funext (fun t=>(hd t).deriv)
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n hn =>
    rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 from by simp,contDiff_succ_iff_deriv]
    refine ⟨hdiff,by simp,?_⟩
    rw [heq]
    exact (hA.of_le (by simp)).clm_apply hn

end DirichletWeylBound.LinearVolterraSolution
