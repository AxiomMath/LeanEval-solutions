module
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.SmoothSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LinearVolterraSeries
open MeasureTheory Set Filter
open scoped Topology Nat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual iterated integrals, without any assumed ODE solution. -/
def term (A : ℝ→E→L[ℝ]E) (x : E) : ℕ→ℝ→E
  | 0,_=>x
  | n+1,t=>∫s in (0:ℝ)..t,A s (term A x n s)

lemma continuous_term {A : ℝ→E→L[ℝ]E} (hA : Continuous A) (x : E) (n : ℕ) :
    Continuous (term A x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    have hc : Continuous (fun s=>A s (term A x n s)) := hA.clm_apply hn
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma hasDerivAt_term_succ {A : ℝ→E→L[ℝ]E} (hA : Continuous A) (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x (n+1)) (A t (term A x n t)) t := by
  have hc := hA.clm_apply (continuous_term hA x n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [CompleteSpace E] in
lemma norm_term {A : ℝ→E→L[ℝ]E} (_hA : Continuous A) {K : ℝ} (hK : 0≤K)
    (hb : ∀s,‖A s‖≤K) (x : E) (n : ℕ) (t : ℝ) :
    ‖term A x n t‖≤(K*|t|)^n/(n.factorial:ℝ)*‖x‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n hn =>
    rw [term]
    calc
      _≤∫s in uIoc (0:ℝ) t,K^(n+1)*|s|^n/(n.factorial:ℝ)*‖x‖ := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards with s
        calc
          ‖A s (term A x n s)‖≤K*‖term A x n s‖ :=
            (A s).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _))
          _≤K*((K*|s|)^n/(n.factorial:ℝ)*‖x‖) := mul_le_mul_of_nonneg_left (hn s) hK
          _=_ := by rw [pow_succ,mul_pow];ring
      _≤(K*|t|)^(n+1)/((n+1).factorial:ℝ)*‖x‖ := by
        apply le_of_abs_le
        rw [←intervalIntegral.abs_intervalIntegral_eq,intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div,intervalIntegral.integral_const_mul,abs_mul,abs_div,abs_mul,
          intervalIntegral.abs_intervalIntegral_eq]
        have H := integral_pow_abs_sub_uIoc (a:=0) (b:=t) n
        simp only [sub_zero] at H
        rw [H]
        simp only [abs_div,abs_pow,abs_norm,abs_of_nonneg hK,abs_abs,Nat.abs_cast]
        rw [abs_of_pos (by positivity : 0<(n:ℝ)+1),Nat.factorial_succ,Nat.cast_mul,
          Nat.cast_add,Nat.cast_one,mul_pow]
        exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

end DirichletWeylBound.LinearVolterraSeries
