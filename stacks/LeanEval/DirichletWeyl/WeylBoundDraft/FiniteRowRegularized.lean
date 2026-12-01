module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLRegularized
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuationRegularity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowRegularized
open Complex FiniteRowCharacterProjection PeriodicRowLFunction

/-- True regularization of the row continuation at w=2. -/
def regularized (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,
    PeriodicLRegularized.regularized q (mass q (project q K ψ)) (w-1)/ψ.LFunction w

lemma regularized_eq (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : w ≠ 2) :
    regularized q K w=(w-2)*FiniteRowContinuation.continued q K w := by
  have hw1 : w-1 ≠ 1 := by intro he; apply hw; exact (sub_eq_iff_eq_add.mp he).trans (by norm_num)
  unfold regularized FiniteRowContinuation.continued
  simp only [PeriodicLRegularized.regularized_eq q _ hw1]
  rw [show w-1-1=w-2 by ring]
  simp only [mul_div_assoc,Finset.mul_sum]

lemma analyticAt_regularized (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 1 < w.re) :
    AnalyticAt ℂ (regularized q K) w := by
  have hw1 : w ≠ 1 := by intro he; simp [he] at hw
  unfold regularized
  apply Finset.analyticAt_fun_sum
  intro ψ hψ
  apply AnalyticAt.div
  · exact ((PeriodicLRegularized.differentiable_regularized q (mass q (project q K ψ))).analyticAt (w-1)).comp
      (f:=fun z : ℂ=>z-1) (analyticAt_id.sub analyticAt_const)
  · exact FiniteRowContinuationRegularity.analyticAt_periodic q ψ hw1
  · exact ψ.LFunction_ne_zero_of_one_le_re (.inr hw1) hw.le

lemma regularized_two (q : ℕ+) (K : ZMod q → ZMod q → ℂ) :
    regularized q K 2=∑ ψ : DirichletCharacter ℂ q,
      ((∑ c : ZMod q,mass q (project q K ψ) c)/(q:ℂ))/ψ.LFunction 2 := by
  simp only [regularized,show (2:ℂ)-1=1 by norm_num,PeriodicLRegularized.regularized_one]

end DirichletWeylBound.FiniteRowRegularized
