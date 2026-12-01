module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowContinuationRegularity
open Complex

lemma analyticAt_periodic (q : ℕ+) (A : ZMod q → ℂ) {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ (ZMod.LFunction A) w := by
  exact DifferentiableOn.analyticAt (fun z hz=>(ZMod.differentiableAt_LFunction A z (.inl hz)).differentiableWithinAt)
    (isOpen_ne.mem_nhds hw)

/-- Dirichlet nonvanishing on Re(w)=1 is used explicitly, not inferred from meromorphy. -/
lemma analyticAt_continued (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ}
    (hw : 1 ≤ w.re) (hw1 : w ≠ 1) (hw2 : w ≠ 2) :
    AnalyticAt ℂ (FiniteRowContinuation.continued q K) w := by
  unfold FiniteRowContinuation.continued
  apply Finset.analyticAt_fun_sum
  intro ψ hψ
  apply AnalyticAt.div
  · exact (analyticAt_periodic q (PeriodicRowLFunction.mass q (FiniteRowCharacterProjection.project q K ψ))
      (show w-1 ≠ 1 by intro he; apply hw2; exact (sub_eq_iff_eq_add.mp he).trans (by norm_num))).comp
      (f:=fun z : ℂ=>z-1) (analyticAt_id.sub analyticAt_const)
  · exact analyticAt_periodic q ψ hw1
  · exact ψ.LFunction_ne_zero_of_one_le_re (.inr hw1) hw

end DirichletWeylBound.FiniteRowContinuationRegularity
