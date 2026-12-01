module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicRowLFunction
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLFunctionMeromorphic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowContinuation
open Complex PrimitiveRowGCD PrimitiveRowSeries FiniteRowCharacterProjection PeriodicRowLFunction

/-- A finite combination of genuine continued periodic/Dirichlet L-functions. -/
def continued (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,
    ZMod.LFunction (mass q (project q K ψ)) (w-1)/ψ.LFunction w

lemma primitive_eq_sum_project (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    {w : ℂ} (hw : 2 < w.re) :
    primitive q K w=∑ ψ : DirichletCharacter ℂ q,primitive q (project q K ψ) w := by
  have ht (x : Primitive q) : term q K w x.1 x.2.val.val=
      ∑ ψ : DirichletCharacter ℂ q,term q (project q K ψ) w x.1 x.2.val.val := by
    simp only [term,←Finset.sum_mul,sum_project]
  unfold primitive
  simp_rw [ht]
  exact Summable.tsum_finsetSum (fun ψ _=>(summable_primitive_norm q (project q K ψ) hw).of_norm)

/-- Agreement of genuine continuation with the absolutely convergent primitive-row series. -/
lemma continued_eq_primitive (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (hK : ∀ a c d : ZMod q,¬IsUnit a→K (a*c) (a*d)=0)
    {w : ℂ} (hw : 2 < w.re) : continued q K w=primitive q K w := by
  rw [primitive_eq_sum_project q K hw]
  apply Finset.sum_congr rfl
  intro ψ hψ
  exact (primitive_eq_LFunction_div q (project q K ψ) ψ (project_scaling q K hK ψ) hw).symm

/-- Global meromorphy includes all denominator zeros and all numerator poles. -/
lemma meromorphic_continued (q : ℕ+) (K : ZMod q → ZMod q → ℂ) : Meromorphic (continued q K) := by
  intro w
  apply MeromorphicAt.fun_sum
  intro ψ hψ
  apply MeromorphicAt.div
  · exact (PeriodicLFunctionMeromorphic.meromorphic_LFunction q (mass q (project q K ψ)) (w-1 )).comp_analyticAt (g:=fun z : ℂ=>z-1)
      (analyticAt_id.sub analyticAt_const)
  · exact PeriodicLFunctionMeromorphic.meromorphic_LFunction q ψ w

end DirichletWeylBound.FiniteRowContinuation
