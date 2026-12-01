module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLFunctionMeromorphic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicLRegularized
open Complex HurwitzZeta

/-- The actual entire Hurwitz regular part used in Mathlib's construction. -/
def hurwitzRegular (a : UnitAddCircle) (s : ℂ) : ℂ :=
  hurwitzZeta a s-1/(s-1)/Gammaℝ s

/-- Entire regularization of the genuine periodic L-function at its unique possible pole. -/
def regularized (q : ℕ+) (A : ZMod q → ℂ) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*((s-1)*(∑ j : ZMod q,A j*hurwitzRegular (ZMod.toAddCircle j) s)+
    (∑ j : ZMod q,A j)/Gammaℝ s)

lemma differentiable_regularized (q : ℕ+) (A : ZMod q → ℂ) : Differentiable ℂ (regularized q A) := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hp := differentiable_id.neg.const_cpow (c:=(q:ℂ)) (Or.inl hq)
  have hsum : Differentiable ℂ (fun s=>∑ j : ZMod q,A j*hurwitzRegular (ZMod.toAddCircle j) s) := by
    apply Differentiable.fun_sum
    intro j hj
    exact (PeriodicLFunctionMeromorphic.differentiable_regularized _).const_mul (A j)
  have hd : Differentiable ℂ (fun s=>(∑ j : ZMod q,A j)/Gammaℝ s) := by
    simp only [div_eq_mul_inv]
    exact differentiable_Gammaℝ_inv.const_mul _
  exact hp.mul (((differentiable_id.sub_const 1).mul hsum).add hd)

/-- Off the actual pole, the entire regularization is exactly (s-1)L(s). -/
lemma regularized_eq (q : ℕ+) (A : ZMod q → ℂ) {s : ℂ} (hs : s ≠ 1) :
    regularized q A s=(s-1)*ZMod.LFunction A s := by
  unfold regularized ZMod.LFunction hurwitzRegular
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  have hs0 : s-1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring

/-- Its value at one is the actual mean of the periodic coefficient. -/
lemma regularized_one (q : ℕ+) (A : ZMod q → ℂ) :
    regularized q A 1=(∑ j : ZMod q,A j)/(q:ℂ) := by
  simp [regularized,Complex.Gammaℝ_one,div_eq_mul_inv,mul_comm,Complex.cpow_neg_one]

end DirichletWeylBound.PeriodicLRegularized
