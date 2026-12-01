module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringContinuation
open Complex AllCuspLogPackets AllCuspFiniteCells AllCuspMellinSeries AllCuspFiniteRowKernel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual cusp scattering continuation uses a finite expression in genuine continued L-functions. -/
def continued (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s *
    ((scale χ i j:ℂ)^(-(2*s))*(AllCuspPrimitiveRows.multiplicity χ i j*
      FiniteRowContinuation.continued ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (2*s)))

lemma primitive_eq_actual (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    PrimitiveRowSeries.primitive ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (2*s)=
      AllCuspPrimitiveRows.series χ i j s := by
  have hw : 2 < (2*s).re := by simp; linarith
  have he := PrimitiveRowSeries.primitive_eq_fiberwise (⟨q,NeZero.pos q⟩:ℕ+)
    (rowKernel (q:=q) χ i j) hw
  refine he.trans ?_
  unfold AllCuspPrimitiveRows.series AllCuspPrimitiveRows.rowSum
  apply tsum_congr
  intro c
  simp only [PrimitiveRowSeries.term,Finset.sum_mul]
  rfl

/-- Exact agreement with the original finite-cusp scattering matrix on its convergence half-plane. -/
lemma continued_eq_scattering (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    continued χ i j s=scattering χ i j s := by
  unfold continued
  rw [FiniteRowContinuation.continued_eq_primitive ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (rowKernel_nonunit χ i j)
    (by simp; linarith),primitive_eq_actual χ i j hs]
  exact (AllCuspPrimitiveRows.scattering_eq_primitive_rows χ i j hs).symm

/-- Entrywise global meromorphy of the actual scattering continuation, with all poles retained. -/
lemma meromorphic_continued (i j : SingularCusp χ) : Meromorphic (continued χ i j) := by
  intro s
  unfold continued
  have hg : MeromorphicAt (fun z : ℂ=>Gamma (z-1/2)) s :=
    (Meromorphic.Gamma (s-1/2)).comp_analyticAt (g:=fun z : ℂ=>z-1/2)
      (analyticAt_id.sub analyticAt_const)
  have hp : AnalyticAt ℂ (fun z : ℂ=>(scale χ i j:ℂ)^(-(2*z))) s := by
    have hc : (scale χ i j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos χ i j).ne'
    exact (((differentiable_id.const_mul (2:ℂ)).neg).const_cpow (c:=(scale χ i j:ℂ))
      (Or.inl hc)).analyticAt s
  have hr : MeromorphicAt (fun z : ℂ=>
      FiniteRowContinuation.continued ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (2*z)) s :=
    (FiniteRowContinuation.meromorphic_continued ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (2*s)).comp_analyticAt
      (g:=fun z : ℂ=>2*z) (analyticAt_const.mul analyticAt_id)
  exact (((MeromorphicAt.const (Real.sqrt Real.pi:ℂ) s).mul hg).div (Meromorphic.Gamma s)).mul
    (hp.meromorphicAt.mul ((MeromorphicAt.const (AllCuspPrimitiveRows.multiplicity χ i j) s).mul hr))

end DirichletWeylBound.AllCuspScatteringContinuation
