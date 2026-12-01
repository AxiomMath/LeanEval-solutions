module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspExtendedColumn

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianSpectralLimit
open Complex Filter AllCuspLogPackets MeasureTheory
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Fixed-point spectral Gaussian approximation for the literal analytically filled cusp column. -/
lemma tendsto_pairing (hχ : χ^2≠1) (j : SingularCusp χ) (z : UpperHalfPlane)
    (a : CompactSmoothL2Tests.space) :
    Tendsto (fun n : ℕ=>∫t : ℝ,
      CompactGaussianMellin.value (SchwartzGaussianConvergence.parameter n) a ((1/2:ℂ)+(t:ℂ)*I)*
        AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)) atTop
      (𝓝 (∫t : ℝ,a.val t*AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I))) := by
  have hc : Continuous (fun t : ℝ=>AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (AllCuspExtendedColumn.analyticAt_column χ hχ j z (s:=(1/2:ℂ)+(t:ℂ)*I)
      (by simp)).continuousAt.comp (f:=fun u : ℝ=>(1/2:ℂ)+(u:ℂ)*I) (x:=t) (by fun_prop)
  obtain ⟨C,hC,hbound⟩ := AllCuspExtendedColumn.strip_bound χ hχ j (K:={z}) (isCompact_singleton)
  apply CompactGaussianLimit.tendsto_pairing a hc hC Real.pi_pos.le
  intro t
  simpa using hbound z (by simp) ((1/2:ℂ)+(t:ℂ)*I) (by simp) (by norm_num)

end DirichletWeylBound.AllCuspGaussianSpectralLimit
