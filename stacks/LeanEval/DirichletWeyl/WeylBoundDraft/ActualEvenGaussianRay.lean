module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayUniqueness
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenSplitGaussianScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualEvenGaussianRay
open Complex MeasureTheory Set Filter
open OriginalCubicSpectralBasis TernaryThetaRamifiedSplitPeriod
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (B : Basis χ) (k : B.ι)

/-- Zeroth-order Gaussian asymptotic of the literal original whole-ray period. -/
theorem tendsto_ray (hk : B.parity k=1) :
    let A := rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
    Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      ∫s : ℝ,(EvenSplitGaussianScaling.weight (1/(4*Real.pi*c^2)) s:ℂ)*star (A s)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*star (A 0))) := by
  let A := rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
  have hA : Continuous A := (ActualSplitRayMoments.basis_contDiff_rayPeriod B k hk).continuous
  apply EvenSplitGaussianScaling.tendsto hA.star (norm_nonneg (A 0,deriv A 0)) (by positivity : 0≤2+|B.lam k|)
  intro s
  rw [norm_star]
  exact (norm_fst_le (A s,deriv A s)).trans (ActualSplitRayUniqueness.basis_growth B k hk s)

end DirichletWeylBound.ActualEvenGaussianRay
