module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalColumnRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRegularColumnGaussianLimit
open Complex Filter AllCuspLogPackets MeasureTheory
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Fixed-point spectral Gaussian approximation for the literal analytically filled cusp column. -/
lemma tendsto_pairing (j : SingularCusp χ) (z : UpperHalfPlane)
    (a : CompactSmoothL2Tests.space) :
    Tendsto (fun n : ℕ=>∫t : ℝ,
      CompactGaussianMellin.value (SchwartzGaussianConvergence.parameter n) a ((1/2:ℂ)+(t:ℂ)*I)*
        AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)) atTop
      (𝓝 (∫t : ℝ,a.val t*AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I))) := by
  obtain ⟨C,hC,hbound⟩ := AllCuspCriticalColumnRegularity.bound χ j z
  exact CompactGaussianLimit.tendsto_pairing a (AllCuspCriticalColumnRegularity.continuous χ j z)
    hC Real.pi_pos.le hbound

end DirichletWeylBound.AllCuspRegularColumnGaussianLimit
