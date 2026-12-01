module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianConvergence
open Classical Complex Filter MeasureTheory AllCuspLogPackets
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Actual physical Gaussian regularization of every original cusp amplitude. -/
def approx (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) : SingularCusp χ→SchwartzMap ℝ ℂ :=
  fun j=>SchwartzGaussianConvergence.approx (g j) n

lemma tendsto_data (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n : ℕ=>AllCuspSchwartzSynthesis.data χ (approx χ g n)) atTop
      (𝓝 (AllCuspSchwartzSynthesis.data χ g)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact SchwartzGaussianConvergence.tendsto_weighted (g j)

/-- Genuine Gaussian-regularized original waves converge strongly in the original quotient L2. -/
lemma tendsto_wave (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n : ℕ=>AllCuspSchwartzSynthesis.wave χ (approx χ g n)) atTop
      (𝓝 (AllCuspSchwartzSynthesis.wave χ g)) :=
  AllCuspSchwartzResolvent.tendsto_wave_of_weighted χ hχ _ _ (tendsto_data χ g)

end DirichletWeylBound.AllCuspGaussianConvergence
