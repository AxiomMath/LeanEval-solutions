module
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.Analysis.Meromorphic.Complex

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicLFunctionMeromorphic
open Complex HurwitzZeta

/-- The Hurwitz zeta regularization from its actual construction is entire. -/
lemma differentiable_regularized (a : UnitAddCircle) :
    Differentiable ℂ (fun s=>hurwitzZeta a s-1/(s-1)/Gammaℝ s) := by
  intro s
  by_cases hs : s=1
  · subst s
    exact differentiableAt_hurwitzZeta_sub_one_div a
  · apply (differentiableAt_hurwitzZeta a hs).sub
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const (1:ℂ)).mul
      ((differentiableAt_id.sub_const (1:ℂ)).inv (sub_ne_zero.mpr hs))).mul
      (differentiable_Gammaℝ_inv s)

/-- Meromorphy of the genuine Hurwitz continuation, retaining its pole at one. -/
lemma meromorphic_hurwitzZeta (a : UnitAddCircle) : Meromorphic (hurwitzZeta a) := by
  intro s
  have hreg : MeromorphicAt (fun z=>hurwitzZeta a z-1/(z-1)/Gammaℝ z) s :=
    ((differentiable_regularized a).analyticAt s).meromorphicAt
  have hpole : MeromorphicAt (fun z : ℂ=>1/(z-1)/Gammaℝ z) s := by
    simp only [div_eq_mul_inv]
    exact ((MeromorphicAt.const 1 s).mul
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv)).mul
      (differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt
  convert hreg.add hpole using 1
  ext z
  exact (sub_add_cancel _ _).symm

/-- Every finite-periodic L-function in Mathlib is genuinely meromorphic. -/
lemma meromorphic_LFunction (q : ℕ+) (A : ZMod q → ℂ) : Meromorphic (ZMod.LFunction A) := by
  intro s
  unfold ZMod.LFunction
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hp : AnalyticAt ℂ (fun z : ℂ=>(q:ℂ)^(-z)) s := by
    exact ((differentiable_id.neg).const_cpow (c:=(q:ℂ)) (Or.inl hq)).analyticAt s
  apply hp.meromorphicAt.mul
  apply MeromorphicAt.fun_sum
  intro j hj
  exact (MeromorphicAt.const (A j) s).mul (meromorphic_hurwitzZeta _ s)

end DirichletWeylBound.PeriodicLFunctionMeromorphic
